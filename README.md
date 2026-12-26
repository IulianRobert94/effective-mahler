# Effective prime parts of polynomial values and a question of Erdős


**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)


[Paper, 10 pages](paper/effective-mahler.pdf) · [LaTeX](paper/effective-mahler.tex) · [Lean entry point](Mahler.lean) · [Printed statements and axioms](verification/lean.txt) · [One-variable proof](Separable.md)

## The question

How large can the part of $(n+1)\cdots(n+k)$ supported on a prescribed set of primes be? Erdős asked for an explicit threshold and an error tending to zero [after display (15) in 1976](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=6). He revisited effectivity [in 1979 on page 76](https://static.renyi.hu/~p_erdos/1979-23.pdf#page=6).

For a finite set $S$, write $[m]_S=\prod_{p\in S}p^{\nu_p(m)}$. For $u\ge1$ put

$$
T(k,u)=2^{15\cdot2^{62}u^4(1+\lfloor\log_2\max(4k+2,8u)\rfloor)^3}.
$$

For every $k,u\ge1$ and $n\ge2$,

$$
\log n\ge T(k,u)\max\left(8,\log((k+1)!),\sum_{p\in S}\log p\right)
\quad\Longrightarrow\quad
[(n+1)\cdots(n+k)]_S<n^{1+1/u}.
$$

The set may vary at each evaluation. For fixed $k,S$ the reciprocal error can be taken to tend to zero by choosing the largest admissible $u\le n$. The threshold is enormous.

A different reading would require a single threshold for **every set of a prescribed size** $r$. We prove in Lean that this works exactly when $k=1$ or $r\le1$. For $k,r\ge2$ we construct arbitrarily large exceptions at exponent $16/15$. The proof uses a two-cutoff estimate for factorials. A stronger qualitative result on pairs of large prime factors was known to Hildebrand and Teräväinen.

## Beyond consecutive integers

| Statement | Where it is checked |
|---|---|
| For a separable polynomial $f$ of degree $k$, every positive divisor $d$ of $f(n)\ne0$ is less than $n^{1+1/u}$ at the threshold with coefficient sum and $\log\operatorname{rad}(d)$ | [Divisor](Mahler/Divisor.lean), [PrimePart](Mahler/PrimePart.lean) |
| The effective block estimate and a vanishing error | [Applications](Mahler/Applications.lean) |
| More than $m^{15}/16$ adjacent pairs up to $m^{15}$ each with a prime above $m^8$ in both entries, for $\log m\ge256$ | [FactorialWeights](Mahler/FactorialWeights.lean), [MovingSupport](Mahler/MovingSupport.lean), [Uniform](Mahler/Uniform.lean) |
| For a nonsingular binary form $F$ of degree $k\ge3$ at a primitive pair, $[F(a,b)]_S$ is less than the absolute value of $F(a,b)$ raised to $(2+1/u)/k$ at an explicit threshold | [Joint height](Mahler/BinaryJoint.lean), [Value bound](Mahler/BinaryForm.lean), [Common multiple](Mahler/BinaryCharts.lean) |
| Pointwise lower bounds for the two cutoffs $A(n)$ and $B(n,k)$ proposed by Erdős | [Pointwise](Mahler/Pointwise.lean), [PrimeWindow](Mahler/PrimeWindow.lean) |
| The known Mahler upper bound in the catalogue for problem 933 | [Variant933](Mahler/Variant933.lean) |

The binary statement uses positive coprime $a\le b$, $b\ge2$, and the two affine polynomials $F(T,1)$ and $F(1,T)$. Lean proves the chart identities imply the bound and supplies a separable common multiple. The reduction of signs and order is in the paper. The fixed-support exponents for both polynomial estimates are due to [Bugeaud, Evertse and Győry](https://arxiv.org/abs/1708.08290). See the [priority record](PRIORITY.md) for recent effective results.

## The binomial questions

Let $U_y(n,k)$ be the part of the binomial coefficient supported on primes up to $y$. For $n\ge4$ and $k\le n$, Lean verifies

$$
U_k(n,k)\ge n^2\quad\Longrightarrow\quad
k>\exp\left((\log\log n/2^{80})^{1/3}\right).
$$

For fixed $k$, the smallest cutoff $B(n,k)$ for which $U_B(n,k)>n^2$ eventually exceeds $\log n/(T(k,1)\log4)$ whenever it exists.

**Written result.** For infinitely many rows, all columns $3\le k\le n-3$ satisfy

$$
\log B(n,k)\ll \frac{\log n}{(\log\log n)^{e^\gamma/2}\log\log\log n},
$$

where $\gamma$ is Euler's constant. The proof on pages 7–8 combines a cyclotomic construction with an estimate of Granville and Ramaré. This theorem is outside the formalization.

[Problem 684](https://www.erdosproblems.com/684) asks for the size of the first hitting index. The sharp upper order remains open here. The two-prime limsup in [Problem 933](https://www.erdosproblems.com/933) is a separate question.

## Verification

The build uses Lean 4.36 and the [pinned arithmetic library](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16). The supporting work on effective Diophantine approximation is due to Alpöge, an anonymous collaborator and Claude, with a Lean edition by Sernau and Claude. See [NOTICE](NOTICE) and [LICENSE](LICENSE). The new [separable box](Mahler/SeparableBox.lean) adapts the short-vector argument in that library.

```sh
lake exe cache get
lake --wfail build
lake env lean Mahler.lean
shasum -a 256 -c verification/sha256.txt
```

The local build completed successfully on 26 December 2026. All [25 dependency checks](verification/axioms.txt) report subsets of `propext`, `Classical.choice` and `Quot.sound`.

[GitHub Actions](https://github.com/IulianRobert94/effective-mahler/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/effective-mahler) · [Bibliographic record](PRIORITY.md)

OpenAI Codex was used as a research, proof development, verification and writing tool.
