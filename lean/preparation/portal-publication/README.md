# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    OEIS A396798 modulo 8, with the corrected starting index

## Original statement

    Let $A(X)=\sum_{n\ge1} a(n)X^n\in\mathbb Z[[X]]$ be the unique ordinary formal power series with zero constant term satisfying
    $$
    A(X)=X+A^{\circ4}(X)\,A^{\circ5}(X).
    $$
    Prove that the residues of $a(n)$ modulo $8$ repeat $1,1,5,5$ from $n=2$. For every integer $j\ge0$, the coefficients of degrees $4j+2,4j+3,4j+4,4j+5$ have residues $1,1,5,5$, respectively.

## Source or original work

    Paul D. Hanna added the first conjecture in OEIS revision 3 (June 16, 2026) with the block starting at n=1. In §1.2 of his October 2026 preprint, Dev D. Goyal points out that a(3)=9 has remainder 1 where that alignment requires 5. Goyal changed the starting index to n=2 in revision 13 (October 28, 2026), and proves the corrected result in Corollary 3.2. The current entry attributes the correction to him.

## Definitions and assumptions

    Define $A^{\circ0}(X)=X$ and $A^{\circ(k+1)}(X)=A^{\circ k}(A(X))$ by formal substitution. The two iterates on the right are multiplied by the ordinary Cauchy product. In Lean the series is represented coefficientwise by stabilization of the right-hand side iterated from zero.
