# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The normalized coefficient limit for OEIS A397244

## Original statement

    Does there exist a real number $L\ne 0$ such that
    $$
    \lim_{n\to\infty}\frac{a(n)}{4^n(n!)^2}=L?
    $$

## Source or original work

    The On-Line Encyclopedia of Integer Sequences, entry A397244 by Paul D. Hanna. The conjecture appears in the unsigned first sentence of the second paragraph under Comments.

## Definitions and assumptions

    Let $A(x)=\sum_{n=0}^{\infty}a(n)x^n\in\mathbb{Z}[[x]]$ be the formal power series determined by $a(0)=a(1)=1$ and, for every $n\in\mathbb{N}$ with $n>1$, by
    $$
    (2n)[x^n]A(x)^{2n}=(2n-1)[x^n]A(x)^{2n+1}.
    $$
    Here $[x^n]$ denotes coefficient extraction.
