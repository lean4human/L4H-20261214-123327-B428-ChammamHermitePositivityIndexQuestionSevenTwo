# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chammam’s Question 7.2 on the Hermite positivity index

## Original statement

    > Question 7.2. What is the exact value of $\operatorname{Ind}_p(H)$? Is $I_p(H)$ an interval, and is $H^\lambda$ positive-definite for all $\lambda\in(0,2]$?
    
    The formalized answer gives the exact index, the entire positivity set, and the entire set of strictly positive-definite powers among positive real exponents.
    
    $$
    \operatorname{Ind}_p(H)=2,\qquad I_p(H)=[0,2],\qquad I_{pd}(H)=(0,2].
    $$

## Source or original work

    Wathek Chammam, On the index of positivity of linear functionals: a complement to the Hermite case and new examples, arXiv:2611.33244v1, November 24, 2026. Section 7, full Question 7.2, printed page 9 and PDF page 9.

## Definitions and assumptions

    Let $H\colon\mathbb R[X]\to\mathbb R$ be the normalized Hermite linear functional with moments
    
    $$
    H(X^{2k})=\frac{(2k)!}{4^k k!},\qquad H(X^{2k+1})=0,\qquad k\in\mathbb N.
    $$
    
    Write $G_H(t)=\sum_{n\ge 0}H(X^n)t^n\in\mathbb R[[t]]$. For each real $\lambda$, define the real Cauchy power $H^\lambda$ by its ordinary formal moment series
    
    $$
    \sum_{n\ge 0} H^\lambda(X^n)t^n=\exp\!\bigl(\lambda\log G_H(t)\bigr).
    $$
    
    Define the positivity set, the positive-definiteness set, and the positivity index as follows.
    
    $$
    \begin{aligned}
    I_p(H)&=\{\lambda\in\mathbb R\mid \lambda\ge 0,\enspace
                    H^\lambda(p^2)\ge 0\ \text{for every }p\in\mathbb R[X]\},\\
    I_{pd}(H)&=\{\lambda\in\mathbb R\mid \lambda>0,\enspace
                    H^\lambda(p^2)>0\ \text{for every nonzero }p\in\mathbb R[X]\},\\
    \operatorname{Ind}_p(H)&=\sup I_p(H)\in[-\infty,+\infty].
    \end{aligned}
    $$
