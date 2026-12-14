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
