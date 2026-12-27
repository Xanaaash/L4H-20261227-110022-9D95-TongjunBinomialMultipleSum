# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A binomial identity with two triple sums and a quadruple sum

## Original statement

    For an integer $n\ge4$, put $B_i=\binom{n-1}{i}$ for $0\le i<n$. Define the following sums and weight, with all indices in this range. An empty sum is zero.
    $$D_r=\sum_{j=0}^{n-r-1}\sum_{i=0}^{n-r-2-j}B_jB_i,\qquad r\in\{0,2\}.$$
    $$F(a,b,c,d)=\frac{(a-b)(c-d)B_a B_b B_c B_d}{(n-a)(n-b)(c+1)(d+1)}.$$
    $$T=\sum_{0\le j<k<\ell<n}\bigl(2F(\ell,j,\ell,k)+F(k,j,\ell,k)\bigr).$$
    $$Q=\sum_{0\le j<k<\ell<m<n}F(\ell,j,m,k).$$
    Does the following identity hold for every such $n$?
    $$\binom{2n-2}{n-3}D_0-\binom{2n-2}{n-1}D_2=n^2(T+2Q).$$

## Source or original work

    tongjun asked the determinant version on MathOverflow and then posted the expanded identity. Johannes Trost checked the latter from four through one hundred. Carlo Beenakker simplified the first double sum. Peter Taylor and GChromodynamics discussed recurrences.

## Definitions and assumptions

    All fractions are taken in $\mathbb Q$. In $D_r$, an upper limit of $-1$ gives an empty inner sum. The strict inequalities apply only to $T$ and $Q$.
