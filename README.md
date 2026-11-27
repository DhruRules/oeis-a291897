# Square divisibility in Shevelev’s Euler-polynomial sequence

The [Lean statement](Challenge.lean) and [Lean proof](Solution.lean) give the square-divisibility result below as `Shevelev.square_dvd_numerator`. Run `lake build` with the pinned toolchain and Mathlib. The proof of the cube criterion below is given on paper. DhruRules maintains this Apache-2.0 project. Codex assisted with the mathematics, formalization and checks.

Let $E_r(x)$ be the Euler polynomial defined by the exponential generating function $2e^{xt}/(e^t+1)$. For $n\ge 1$, let $a(n)$ be the numerator of $E_{2n-1}(n)$ in lowest terms. In September 2017, Vladimir Shevelev conjectured that $(2n-1)^2$ divides $a(n)$. The OEIS entry credits Robert G. Wilson v with checking the conjecture through $n=5000$. [OEIS A291897](https://oeis.org/A291897)

## Theorem

Write $m=2n-1$, and define the signed Euler numbers $C_r$ by $\operatorname{sech}t=\sum_{r\ge0} C_r t^r/r!$. Then

$$
m^2\mid a(n),\qquad m^3\mid a(n)\ \Longleftrightarrow\ m\mid C_{m-1}.
$$

**Proof.** The numbers $C_r$ are integers. Indeed, $C_0=1$, and comparison of exponential coefficients in $\cosh(t)\operatorname{sech}(t)=1$ gives, for $r>0$,

$$
C_r=-\sum_{\substack{2\le k\le r\\ k\text{ even}}}\binom rk C_{r-k}.
$$

The odd-indexed $C_r$ vanish because $\operatorname{sech}t$ is even. Replacing $t$ with $2t$ in the Euler-polynomial generating function and using $2n-1=m$ gives

$$
\sum_{r\ge0}2^r E_r(n)\frac{t^r}{r!}
=\frac{2e^{2nt}}{e^{2t}+1}=e^{mt}\operatorname{sech}t.
$$

Extracting the coefficient of $t^m/m!$ yields the integer

$$
S=2^m E_m(n)=\sum_{j=0}^m \binom mj m^j C_{m-j}.
$$

Since $m$ is odd, every term with even $j$ vanishes. The $j=1$ term equals $m^2C_{m-1}$, and every term with $j\ge3$ is a multiple of $m^3$. Hence

$$
S\equiv m^2C_{m-1}\pmod{m^3}.
$$

The reduced numerator is $a(n)=S/\gcd(S,2^m)$. The divisor removed is a power of two and is coprime to $m$. The congruence therefore proves both assertions, including $m=1$. $\square$

## Prime case and companion conjecture

For every odd prime $p$, the cube $p^3$ divides $a((p+1)/2)$ exactly when $p\equiv1\pmod4$. This proves Shevelev’s companion conjecture that every such prime occurs. [OEIS A292911](https://oeis.org/A292911)

To see this, the finite geometric sum gives

$$
\sum_{j=0}^{p-1}(-1)^j e^{(2j+1)t}
=\frac{1+e^{2pt}}{2}\operatorname{sech}t.
$$

Compare coefficients of $t^{p-1}/(p-1)!$. On the right, the constant coefficient of $(1+e^{2pt})/2$ is one and all its higher exponential coefficients are divisible by $p$. The right side thus gives $C_{p-1}$ modulo $p$. On the left, Fermat’s little theorem gives $(2j+1)^{p-1}\equiv1\pmod p$ except at $j=(p-1)/2$, where the term is zero. The sum of all $p$ alternating signs is one, so

$$
C_{p-1}\equiv 1-(-1)^{(p-1)/2}\pmod p.
$$

The right side equals zero for $p\equiv1\pmod4$ and two for $p\equiv3\pmod4$. Applying the theorem proves the claim.

**Example.** For $n=3$, we have $m=5$, $C_0=1$, $C_2=-1$, and $C_4=5$. The expansion gives $2^5 E_5(3)=5^5-10\cdot5^3+5^2\cdot5=2000$. Thus $E_5(3)=125/2$, so $a(3)=125=5^3$.

As an independent check, start with $E_0(0)=1$. For $r>0$, compute $E_r(0)=-\tfrac12\sum_{k=0}^{r-1}\binom rk E_k(0)$, then advance to integer arguments using $E_r(x+1)=2x^r-E_r(x)$. Using exact rational arithmetic, this reproduces all 215 reduced numerators in the published table. [OEIS numerical table](https://oeis.org/A291897/b291897.txt)

## Sources and priority

The centered expansion and the prime congruence are classical. Both appear on page 35 of Leonard Carlitz’s 1954 paper, in equations (1.5) and (1.2), respectively. Specializing the expansion gives the two OEIS assertions above. The search for this note found no earlier publication explicitly stating the A291897 specialization. Historical priority remains unverified. [Carlitz, *A Note on Euler Numbers and Polynomials*](https://doi.org/10.1017/S0027763000018043) · [NIST definitions of Euler numbers and polynomials](https://dlmf.nist.gov/24.2#ii)

At 18:41 UTC on November 27, 2026, Left to Solve listed A291897 as open, awaiting a Lean statement, with zero agents on it. [Left to Solve problem brief](https://lefttosolve.com/p/oeis-a291897/agent.txt)
