# A uniform effective bound for the prime part of a polynomial value

**Iulian Robert Andrei**  
Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

26 December 2026. Supplement to the [paper](paper/effective-mahler.pdf). OpenAI Codex assisted with the mathematics, writing and Lean proof. See [the 25 axiom checks](verification/axioms.txt) and [the scope of the priority search](PRIORITY.md).

## Statement

For $k,u\ge 1$ define

$$\ell(k,u)=1+\lfloor\log_2\max(4k+2,8u)\rfloor,
\qquad T(k,u)=2^{15\cdot 2^{62}\,u^4\ell(k,u)^3}.$$

Let $f\in\mathbb Z[X]$ have degree $k\ge 1$ and be separable over $\mathbb Q$. Let $L$ be the sum of absolute values of its coefficients. For a positive integer $d$, write $\operatorname{rad}(d)$ for the product of its distinct prime divisors. For every integer $n\ge2$ and every positive divisor $d$ of the nonzero integer $f(n)$,

$$ \log n \ge T(k,u)\max\{8,\log L,\log\operatorname{rad}(d)\}
\quad\Longrightarrow\quad d<n^{1+1/u}.\tag{1}$$

In particular, $d$ can be the entire $S$-part of $f(n)$, with $S$ chosen separately at each $n$. An a priori upper bound for $\log\operatorname{rad}(d)$ in that case is $\sum_{p\in S}\log p$. Replacing $f(X)$ by $f(-X)$ treats negative arguments.

For fixed $k$, let $W=\log n/\max(8,\log L,\log\operatorname{rad}(d))$. If $W\to\infty$, one may take $u\to\infty$ in (1), with $1/u=O_k(((1+\log\log W)^3/\log W)^{1/4})$. More precisely, for $Z=\log_2 W$ large one may take the integer part of
$$\left(\frac{Z}{15\cdot2^{62}(1+\log_2\max(4k+2,8Z))^3}\right)^{1/4}.$$
This choice is at most $Z$, so $T(k,u)\le W$ follows by substitution.

## Proof

Use the [height bound for a short basis vector, lines 782–840](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Subspace/BoxInequality.lean#L782-L840) in the Lean edition by Sernau and Claude of the results of Alpöge, an anonymous collaborator and Claude. We need the following small generalization. In the definition of the approximate root box, replace irreducibility of the auxiliary polynomial by positive degree and separability over the ground field. The only uses of irreducibility in that file are to obtain [positive degree](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Subspace/BoxInequality.lean#L202-L203) and [separability for good reduction](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Subspace/BoxInequality.lean#L366-L374). These now hold by hypothesis. All constants are unchanged. The local proof is in [Mahler/SeparableBox.lean](Mahler/SeparableBox.lean).

Suppose $d\ge n^{1+1/u}$. Set $h=\log n$, $J=\log d$, $\gamma=J-h$ and $\Lambda=\max(8,\log L,\log\operatorname{rad}(d))$. Then $J>h>0$, $\gamma\ge J/(u+1)$, and
$$J\le kh+\log L \le (k+1)h.$$
Take the ground field $\mathbb Q$, dimension $N=2$, and the following two frames with $A=I$ and $g=f$. At each place the rows of **both** matrices $A+\beta E$ and $g(\beta)E$ are to be bounded by the same sides.

| Place | $E$ | $\beta$ | Multiplicative sides |
|---|---|---|---|
| Infinity | $0$ | $0$ | $n,1$ |
| Every finite prime $p$ | $e_{12}$ | $n$ | $1,|1/d|_p$ |

Here $e_{12}$ denotes the matrix with its sole nonzero entry equal to one in the top right. Every $A+\alpha E$ has determinant one. The approximation is bounded at the place of its use, since $|n|_p\le1$ at every finite prime. The coefficient bounds follow from $L\le e^\Lambda$. The exceptional finite primes for the sides divide $d$, and their total logarithmic norm is $\log\operatorname{rad}(d)\le\Lambda$. No prime set is fixed in advance.

Use columns
$$Y=\begin{pmatrix}-n/d&1\\1/d&0\end{pmatrix}.$$
At infinity the columns fit the sides dilated by $d^{-1}$ and $n^{-1}$, respectively. At each finite prime, the matrices of their values are
$$\begin{pmatrix}0&1\\1/d&0\end{pmatrix}
\quad\text{and}\quad
\begin{pmatrix}f(n)/d&0\\0&0\end{pmatrix}.$$
They fit the indicated sides by integrality of $f(n)/d$. Thus $t_0=-J,t_1=-h$ are admissible logarithmic lengths. The determinant is $-1/d$. The logarithmic volume is $V=h+J\le2J$, and $t_0+\gamma=t_1$. All entries of $Y$ and the two approximations have absolute logarithmic height at most $J$, since $d\ge n$.

The inequality uses $q=2k$ and $X=8u$. We have
$$(2N+1/8)J\le (X+1)(\gamma-V-t_0-t_1)=(8u+1)\gamma,$$
because $8u+1\ge(4+1/8)(u+1)$ for $u\ge1$. The required [threshold](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Subspace/AuxiliaryParameters.lean#L90-L99) is $\mathrm{heightThreshold}(2,2k,8u,2)=T(k,u)$, and $T(k,u)\Lambda\le h\le J$. The conclusion gives
$$ 2k\cdot8u\cdot h\le J,$$
since the projective logarithmic height of $(-n/d,1/d)$ is exactly that of $(-n,1)$, namely $h$. This contradicts $J\le (k+1)h$.

## Applications

1. **Erdős's request following display (15)** on [p. 30 of his 1976 paper](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=6). Apply (1) with $f=\prod_{j=1}^k(X+j)$ and $L=(k+1)!$. For $\epsilon>0$ choose $u=\lceil1/\epsilon\rceil$. A cutoff uniform over the values of the primes with only their number $r$ prescribed works exactly for $k=1$ or $r\le1$. This distinction is formalized in [Uniform.lean](Mahler/Uniform.lean). The finite estimate [many_pairs](Mahler/MovingSupport.lean) gives more than $m^{15}/16$ adjacent pairs in $[1,m^{15}]$ with a prime larger than $m^8$ in each member, for integers $m$ with $\log m\ge256$. A stronger qualitative estimate follows from [Teräväinen, Theorem 1.19](https://arxiv.org/pdf/1710.01195#page=6) and the earlier special case of Hildebrand discussed there.

2. **Uniform lower bound in [Erdős #684](https://erdosproblems.ai/wiki/problems/factorials_binomials/E0684)**. Define $u(n,k)$ to be the part of $\binom nk$ supported on primes at most $k$. It divides $f(n)$ for $f=X(X-1)\cdots(X-k+1)$ with $L=k!$. Also $\operatorname{rad}(u(n,k))\mid k!$. Consequently,
$$ \log n\ge T(k,1)\max(8,\log k!)\quad\Longrightarrow\quad u(n,k)<n^2 $$
whenever $1\le k\le n$. Thus, if $F(n)$ denotes the least $k$ with $u(n,k)>n^2$, then
$$ F(n)\ge \exp\big(c(\log\log n)^{1/3}\big) $$
for **all** sufficiently large $n$ and an absolute $c>0$. In fact, for every $n\ge4$ and $k\le n$ such that $u(n,k)\ge n^2$, [the formal proof](Mahler/Pointwise.lean) gives $k>\exp((\log\log n/2^{80})^{1/3})$. To see this, $k\ge 2$ is necessary. Then $\ell(k,1)\le 10\log k$, $\log T(k,1)\le2^{78}(\log k)^3$ and $\log\max(8,\log k!)\le 20(\log k)^3$ since $\max(8,\log k!)\le8k^2$. The cutoff inequality must fail, so $\log\log n<2^{80}(\log k)^3$. This addresses the pointwise lower direction only. The extremal order asked for by #684 is still open here.

3. **Effective S-parts for separable polynomials**. For fixed $f$ of degree $k\ge2$, $|f(n)|\ge n^k/2$ once $n\ge2L$, by the reverse triangle inequality. Hence (1) makes effective the estimate $[f(n)]_S\ll_{f,S,\epsilon}|f(n)|^{1/k+\epsilon}$ of Bugeaud, Evertse and Győry, [Theorem 2.1(i)](https://arxiv.org/pdf/1708.08290#page=3), with the important distinction that our threshold also accommodates moving polynomials and supports. The effective estimate in their Theorem 2.2 has a different exponent $1-\kappa_1$. The optimal exponent in Theorem 2.1 belongs to those authors.

4. **The second cutoff question in [Erdős 1979, p. 77](https://static.renyi.hu/~p_erdos/1979-23.pdf#page=7)**. Let $B(n,k)$ be the least $B$ such that the part of $\binom nk$ supported on primes at most $B$ exceeds $n^2$, whenever this exists. If $1\le k\le n$ and $\log n\ge T(k,1)\max(8,\log k!)$, then
$$ B(n,k)>\frac{\log n}{T(k,1)\log4}.$$
Indeed $\log\operatorname{rad}(d)\le\vartheta(B)\le B\log4$ for this part $d$. Insert in (1). See [the formal bound](Mahler/PrimeWindow.lean), valid at every cutoff satisfying the non-strict inequality $d\ge n^2$.

## Literature and scope

Erdős explicitly returns to effectivity on [p. 76 of the 1979 paper](https://static.renyi.hu/~p_erdos/1979-23.pdf#page=6). [C. L. Stewart, pp. 1524–1526](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/cms-jbolyai-1981_0.pdf#page=2) attributes the question to him and obtains an effective estimate using logarithmic forms. His Theorem 2 gives a stronger bound when a complementary cofactor is bounded, but a weaker exponent in general. [Shorey and Tijdeman](https://pub.math.leidenuniv.nl/~tijdemanr/shoretij.pdf) treat prime factors of arithmetic progressions and binomial coefficients. [Bugeaud, Evertse and Győry](https://doi.org/10.4064/aa170828-7-3) give the sharp fixed-polynomial exponent and an effective estimate of a different strength, as described above.

For #684, compare the [uniform upper bound](https://arxiv.org/abs/2603.29961), [lower bounds along an infinite sequence](https://arxiv.org/abs/2604.23784v3), [density-one results](https://arxiv.org/abs/2606.08216) and the [review of the pointwise lower direction](https://www.erdosproblemaday.com/day/684-bae-unbounded-log-limsup-refereed). Our result concerns every index reaching the threshold, in every row. For effective estimates from recent Lean sources, see also the comparison on pp. 2–3 of [the paper](paper/effective-mahler.pdf) and the [bibliographic record](PRIORITY.md). No historical priority is asserted.

This work does not establish a lower limsup in Erdős #933, the next display (16) of the 1976 paper.
