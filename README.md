# A binomial identity with two triple sums and a quadruple sum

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

A binomial identity with two triple sums and a quadruple sum

https://api.stackexchange.com/2.3/revisions/0357232D-6BBE-4440-BD26-F47216687E0A?site=mathoverflow&filter=%21X%2Ae7ZtwXGmYxmriqOsSXO

Paper 6b2de6bbc99e03ca523e066a / 3 / root

SHA-256: b83261df163a1187a037f790c61f020ea5616e46d4bb77f39640d9647f775855

MathOverflow 483192, first revision, the request for a proof, the full displayed equation and the condition immediately below it.

I encountered the equation below, encountered a problem that has been bothering me for a long time
Does anyone have an idea how to prove it? I would be extremely grateful to you if you come up with an ending solution.
$$
\begin{align*}
&\binom{2n-2}{n-3}\sum^{n-1}_{j=0}\sum^{n-j-2}_{\ell=0}\binom{n-1}{j}\binom{n-1}{\ell}-\binom{2n-2}{n-1}\sum^{n-3}_{j=0}\sum^{n-j-4}_{\ell=0}\binom{n-1}{j}\binom{n-1}{\ell} \\
&=2n^{2}\sum^{n-1}_{\ell=2}\sum^{\ell-1}_{k=1}\sum^{k-1}_{j=0}\frac{(\ell-k)(\ell-j)}{(k+1)(\ell+1)(n-j)(n-\ell)}(\binom{n-1}{\ell})^{2}\binom{n-1}{k}\binom{n-1}{j}+n^{2}\sum^{n-1}_{\ell=2}\sum^{\ell-1}_{k=1}\sum^{k-1}_{j=0}\\
&\frac{(k-j)(\ell-k)}{(k+1)(\ell+1)(n-k)(n-j)}\binom{n-1}{\ell}(\binom{n-1}{k})^{2}\binom{n-1}{j}+2n^{2}\sum^{n-1}_{m=3}\sum^{m-1}_{\ell=2}\sum^{\ell-1}_{k=1}\sum^{k-1}_{j=0}\\
&\frac{(\ell-j)(m-k)}{(k+1)(m+1)(n-\ell)(n-j)}\binom{n-1}{m}\binom{n-1}{\ell}\binom{n-1}{k}\binom{n-1}{j},
\end{align*}
$$
where $n\geq 4$, and $\binom{n-1}{j}$ is binomial coefficient.
