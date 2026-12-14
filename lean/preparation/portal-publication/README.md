# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Maximal order of the sum of largest prime powers

## Original statement

    Let $m(x)=\max_{1\le n\le x} f(n)$, where $f(n)$ is the prime-power sum defined below. Does the following asymptotic formula hold?
    $$m(x)=(1+o(1))\frac{x\log x}{\log\log x}\qquad (x\to\infty)$$

## Source or original work

    Paul Erdős, On two unconventional number theoretic functions and on some related problems, 1984, printed page 114, conjecture (5). The prime-power sum is defined on page 113.

## Definitions and assumptions

    For each positive integer $n$ and each distinct prime divisor $p$ of $n$, let $a_p(n)$ be the unique integer with $p^{a_p(n)}\le n<p^{a_p(n)+1}$. Set $f(n)=\sum_{p\mid n,\ p\text{ prime}}p^{a_p(n)}$, with $f(1)=0$ by the empty sum. The limit is over positive integers $x$, and $\log$ denotes the natural logarithm.

## Source attribution

Authors: Paul Erdős

Location: Paul Erdős, printed page 114, conjecture (5). Definition of the prime-power sum on page 113.

Paul Erdős posed the full limit and proved the corresponding limit superior in Theorem 4 of the same paper. Kenta Kitamura's fixed Lean development supplies a proof of the full limit for natural endpoints.

Previous manuscript commit: `360f48e8574ebd3348842d8835de6b846a330fdf`

## 中文题名

最大素数幂之和的最大阶

## 中文题面

令 $m(x)=\max_{1\le n\le x} f(n)$，其中 $f(n)$ 是下文定义的素数幂之和。问下列渐近式是否成立？
$$m(x)=(1+o(1))\frac{x\log x}{\log\log x}\qquad (x\to\infty)$$

## 中文假设

对每个正整数 $n$ 和它的每个不同素因子 $p$，取满足 $p^{a_p(n)}\le n<p^{a_p(n)+1}$ 的唯一整数 $a_p(n)$。令 $f(n)=\sum_{p\mid n,\ p\text{ 为素数}}p^{a_p(n)}$。空和为零，因此 $f(1)=0$。极限沿正整数 $x$ 取得，$\log$ 表示自然对数。

## 中文来源说明

保罗·埃尔德什（Paul Erdős），《论两个非常规数论函数及若干相关问题》，1984 年，印本第 114 页式（5）的猜想。素数幂之和定义于第 113 页。
