# -*- coding: utf-8 -*-
"""
p580：Zhao [Zha11] 参数链的最优取值（v3）—— 精确有理数验证

修正 v2 的一处错误：v2 取 rho1 = rho/3，但 part2 断言 6.18 的证明里写的是
    "由 (4.5) 与 rho_1^3 = rho >> eta"
且 §4.4 的 16*rho + 16*rho_1 < 32*rho_1 只有 rho_1 > rho 时成立。
故 rho_1 = rho^{1/3}，约束 24 应为 alpha >= 32*rho^{1/3} + 2*eta，
约束 22 应为 rho^{1/3} > 4.5*sqrt(d) + eta + 1/k。

另外补入 v2 漏掉的三条约束：
    (36) 8*eta + 3*gamma <= rho/20        [part2 引理 3.5 第 2 部分，eps1=8eta, eps2=rho0/2]
    (37) 2*d^{1/4} <= eta/2               [part2 引理 3.6]
    (38) alpha0^2 > eps                   [part2 断言 2.3: 4*alpha0^2*n > 2*c_f+1, c_f<=2*eps*N]
    (39) eps < rho/20                     [part2 断言 6.16]
    (41) rho >= 200*sqrt(d)+60*d^{1/4}+60*gamma   [part2 引理 3.5 第 2 部分，f_b<d^{1/4}n]
    (42) 4*rho >= 5*d                     [part2 断言 6.17]

全部量都是有理数：d^{1/4}=eta^3/c, sqrt(d)=eta^6/c^2, d^{3/4}=eta^9/c^3，
rho^{1/3}=alpha/33 也是有理数。
"""
from fractions import Fraction as F
import math


def log10q(x):
    def lg(n):
        b = n.bit_length()
        sh = max(0, b - 60)
        return math.log10(n >> sh) + sh * math.log10(2)
    return lg(x.numerator) - lg(x.denominator)


# ---------------------------------------------------------------- 参数
theta0 = F(1, 1782) ** 2
a14 = theta0 / 40 - theta0 ** 2 / 1600      # alpha^(1/4)
alpha = a14 ** 4
rho13 = alpha / 33                          # rho^{1/3}
rho = rho13 ** 3
eta = rho / 200
c = F(3003, 200)                            # d^(1/4) = eta^3 / c
d = eta ** 12 / c ** 4
d14 = eta ** 3 / c
d12 = eta ** 6 / c ** 2
d34 = eta ** 9 / c ** 3
gamma = d12 / 8
eps = 2 * d ** 2 / 33
a12 = a14 ** 2
rho0 = rho / 10
alpha0 = alpha / 16
c_par = F(1, 1024)

ok_all = True
rows = []


def chk(no, desc, cond):
    global ok_all
    ok_all = ok_all and bool(cond)
    rows.append((no, desc, bool(cond)))


# ---------------------------------------------------------------- 约束
chk(1,  "6*eps < d",                                6 * eps < d)
chk(2,  "16*eps < d^2  (4*sqrt(eps) < d)",          16 * eps < d ** 2)
chk(3,  "4*eps < gamma",                            4 * eps < gamma)
chk(4,  "8*gamma <= sqrt(d)",                       8 * gamma <= d12)
chk(5,  "6*gamma+4*eps <= d^(1/4)-20*d^(3/4)",      6 * gamma + 4 * eps <= d14 - 20 * d34)
chk(6,  "5*sqrt(d) > 6*gamma+4*eps",                5 * d12 > 6 * gamma + 4 * eps)
chk(7,  "d <= 1/16",                                d <= F(1, 16))
chk(8,  "192*sqrt(d) <= alpha",                     192 * d12 <= alpha)
chk(9,  "4*d^(1/4) <= eta",                         4 * d14 <= eta)
chk(10, "15*d^(1/4) <= eta",                        15 * d14 <= eta)
chk(11, "10*sqrt(d)+4*d^(1/4)+4*eps < eta",         10 * d12 + 4 * d14 + 4 * eps < eta)
chk(12, "eta <= alpha/64",                          eta <= alpha / 64)
chk(13, "eta^3 >= 15*sqrt(d)+15*d^(1/4)+3*gamma",   eta ** 3 >= 15 * d12 + 15 * d14 + 3 * gamma)
chk(14, "eta^3 >= 10*sqrt(d)+4*d^(1/4)+3*gamma",    eta ** 3 >= 10 * d12 + 4 * d14 + 3 * gamma)
chk(15, "eta^3 >= 10*sqrt(d)+3*gamma",              eta ** 3 >= 10 * d12 + 3 * gamma)
chk(16, "2*rho > sqrt(d)",                          2 * rho > d12)
chk(17, "8*eta < rho",                              8 * eta < rho)
chk(18, "3*rho >= 9*eta+8*gamma",                   3 * rho >= 9 * eta + 8 * gamma)
chk(19, "80*eta+4*d^(1/4)/rho <= 1",                80 * eta + 4 * d14 / rho <= 1)
chk(20, "1/4 > 12*sqrt(d)+3*rho0",                  F(1, 4) > 12 * d12 + 3 * rho0)
chk(21, "rho0 >= 9*sqrt(d)+4*d^(1/4)",              rho0 >= 9 * d12 + 4 * d14)
chk(22, "rho^(1/3) > 4.5*sqrt(d)+eta+2*eps",        rho13 > F(9, 2) * d12 + eta + 2 * eps)
chk(23, "16.5*(1-8*eta) > 16",                      F(33, 2) * (1 - 8 * eta) > 16)
chk(24, "alpha >= 32*rho^(1/3)+2*eta",              alpha >= 32 * rho13 + 2 * eta)
chk(25, "3*rho < alpha",                            3 * rho < alpha)
chk(26, "alpha0 >= 4*eta",                          alpha0 >= 4 * eta)
chk(27, "12*sqrt(d) < alpha0",                      12 * d12 < alpha0)
chk(28, "4*alpha0^2 > 8*eps^2",                     4 * alpha0 ** 2 > 8 * eps ** 2)
chk(29, "alpha/2 > 2*eps",                          alpha / 2 > 2 * eps)
chk(30, "1/2 > eta+eta^3+12*sqrt(d)",               F(1, 2) > eta + eta ** 3 + 12 * d12)
chk(31, "eta^3+2eps^2+3gamma < 2eta^3(1-2eps)",     eta ** 3 + 2 * eps ** 2 + 3 * gamma < 2 * eta ** 3 * (1 - 2 * eps))
chk(32, "eta^3+2eps^2+3gamma < eta^2(1-2eps)/2",    eta ** 3 + 2 * eps ** 2 + 3 * gamma < eta ** 2 * (1 - 2 * eps) / 2)
chk(33, "1/2 > 4*eta+2*eta^3",                      F(1, 2) > 4 * eta + 2 * eta ** 3)
chk(34, "alpha <= c = 1/1024",                      alpha <= c_par)
chk(35, "40*alpha^(1/4)+sqrt(alpha) <= theta0",     40 * a14 + a12 <= theta0)
chk(36, "8*eta+3*gamma <= rho/20",                  8 * eta + 3 * gamma <= rho / 20)
chk(37, "2*d^(1/4) <= eta/2",                       2 * d14 <= eta / 2)
chk(38, "alpha0^2 > eps",                           alpha0 ** 2 > eps)
chk(39, "eps < rho/20",                             eps < rho / 20)
chk(40, "(33/2)*(1-8*eta)*rho > 16*rho",            F(33, 2) * (1 - 8 * eta) * rho > 16 * rho)
chk(41, "rho >= 200*sqrt(d)+60*d^(1/4)+60*gamma",   rho >= 200 * d12 + 60 * d14 + 60 * gamma)
chk(42, "4*rho >= 5*d",                             4 * rho >= 5 * d)

# ---------------------------------------------------------------- 输出
print("=" * 78)
print("p580 参数链最优取值 v3 (精确有理数验证, rho1 = rho^(1/3))")
print("=" * 78)
for name, val in [("alpha", alpha), ("rho", rho), ("eta", eta),
                  ("d", d), ("gamma", gamma), ("eps", eps)]:
    print("  %-6s log10 = %14.4f" % (name, log10q(val)))
print()
print("  %-4s %-52s %s" % ("#", "约束", "结果"))
print("  " + "-" * 72)
for no, desc, ok in rows:
    print("  %-4d %-52s %s" % (no, desc, "OK" if ok else "**FAIL**"))
print()
print("  全部通过:", ok_all)

logK = log10q(F(4, 1)) - 5 * log10q(eps)
initB = (math.log(100) - 5 * log10q(eps) * math.log(10)) / math.log(4) + 1
print()
print("  K = floor(4/eps^5):  log10(K) = %.2f" % logK)
print("  initialBound(eps,1) ~ %.1f" % initB)
print("  ==> N0 = Theta( 4^^(10^%.2f) )" % logK)
print()
print("  对比：")
print("    p580_explicit_bound.md (原)   log10(K) = 40912141")
print("    tighten.py (v1)               log10(K) = 4222.61")
print("    tighten_v2.py (rho1=rho/3)    log10(K) = 4176.95   <-- 用了错误的 rho1")
print("    本脚本  (v3, rho1=rho^(1/3))  log10(K) = %.2f" % logK)
print()
print("  参数无关下界（仅用 C1,C2 + 约束 24,36,35）：")
# alpha <= (theta0/40)^4
lb_alpha = 4 * (math.log10(1 / 1782 ** 2) - math.log10(40))
# rho <= (alpha/32)^3   [约束 24: alpha >= 32*rho^(1/3)+2*eta]
lb_rho = 3 * (lb_alpha - math.log10(32))
# eta <= rho/160       [约束 36: 8*eta+3*gamma <= rho/20]
lb_eta = lb_rho - math.log10(160)
# d <= eta^12/15^4     [C1: eta^3 >= 15*d^(1/4)+...]
lb_d = 12 * lb_eta - 4 * math.log10(15)
# eps <= d^2/16        [C2: 4*sqrt(eps) < d]
lb_eps = 2 * lb_d - math.log10(16)
print("    log10(alpha) <= %.2f" % lb_alpha)
print("    log10(rho)   <= %.2f" % lb_rho)
print("    log10(eta)   <= %.2f" % lb_eta)
print("    log10(d)     <= %.2f" % lb_d)
print("    log10(eps)   <= %.2f" % lb_eps)
print("    log10(K)     >= %.2f" % (math.log10(4) - 5 * lb_eps))
