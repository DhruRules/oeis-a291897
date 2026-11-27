# Carlitz’s prime-power congruence and cube divisibility in two Euler sequences

Leonard Carlitz proved a prime-power congruence for the signed Euler numbers in 1954. This repository formalizes his Theorem 1 and applies it to two conjectures Vladimir Shevelev posed in the OEIS in 2017. The proof also explains the composite example that Peter J. C. Moses found at index 553. [Carlitz, pp. 35–36](https://doi.org/10.1017/S0027763000018043) · [OEIS A291897](https://oeis.org/A291897) · [OEIS A292911](https://oeis.org/A292911)

## The four theorems

Write $C_k$ for the signed Euler numbers, defined by $\operatorname{sech}(t)=\sum_{k\ge0} C_k t^k/k!$. Thus $C_0=1$, $C_2=-1$, $C_4=5$, and the odd-indexed terms vanish. Write $E_m(x)$ for the Euler polynomial with generating function $2e^{xt}/(e^t+1)$. For $n\ge1$, put $m=2n-1$ and let $a(n)$ be the numerator of $E_m(n)$ in lowest terms. [NIST definitions](https://dlmf.nist.gov/24.2#ii)

| Lean declaration in the Shevelev namespace | Statement |
| --- | --- |
| `carlitz_prime_power` | For an odd prime $p$, $e\ge1$, and a positive even index $k$ divisible by $p^{e-1}(p-1)$, the residue of $C_k$ modulo $p^e$ is $0$ when $p\equiv1\pmod4$ and $2$ when $p\equiv3\pmod4$. |
| `cube_dvd_numerator_iff` | For every $n\ge1$, $m^3$ divides $a(n)$ if and only if $m$ divides $C_{m-1}$. |
| `prime_cube_iff` | For every odd prime $p$, $p^3$ divides $a((p+1)/2)$ if and only if $p\equiv1\pmod4$. |
| `square_dvd_numerator` | For every $n\ge1$, $m^2$ divides $a(n)$. |

All four declarations are selected for comparison. The prime classification proves Shevelev’s inclusion conjecture in A292911 and determines what happens for primes in the other odd residue class. [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator configuration](comparator.json)

## The finite-sum proof of Carlitz’s congruence

For an odd modulus $q$, work in $\mathbb Z/q\mathbb Z$ and put

$$
T_k=\sum_{j=0}^{q-1}(-1)^j(2j+1)^k.
$$

Then $T_0=1$. For $r>0$, expand $(x+1)^{2r}+(x-1)^{2r}$ by the binomial theorem and set $x=2j+1$. Summing with alternating signs cancels neighboring terms. Both endpoints, $0^{2r}$ and $(2q)^{2r}$, vanish modulo $q$. Since $2$ is invertible, this gives

$$
\sum_{i=0}^{r}\binom{2r}{2i}T_{2i}=0.
$$

These are the initial value and recurrence for $C_{2r}$ from $\cosh(t)\operatorname{sech}(t)=1$. Induction gives $T_{2r}=C_{2r}$ modulo $q$.

Take $q=p^e$ and a positive multiple $k$ of $\varphi(q)$. Euler’s theorem gives $(2j+1)^k=1$ modulo $q$ when $p$ does not divide $2j+1$. When $p$ divides $2j+1$, the power is zero modulo $q$ because $k\ge e$. In each block of $p$ indices, only the middle term is missing from the alternating sum of ones. The block signs alternate and there are $p^{e-1}$ blocks, an odd number. Consequently $C_k\equiv 1-(-1)^{(p-1)/2}\pmod{p^e}$. This is Carlitz’s equation (1.3). Carlitz credits Nielsen with the modulus-$p$ congruence in equation (1.2). [Carlitz, Theorem 1](https://doi.org/10.1017/S0027763000018043)

## From signed Euler numbers to reduced numerators

The classical centered expansion, obtained from $2e^{2nt}/(e^{2t}+1)=e^{mt}\operatorname{sech}(t)$, gives

$$
S=2^mE_m(n)=\sum_{j=0}^{m}\binom mj C_{m-j} m^j
   \equiv m^2 C_{m-1}\pmod{m^3}.
$$

Terms with even $j$ vanish, the term with $j=1$ is $m^2 C_{m-1}$, and terms with $j\ge3$ contain $m^3$. Reducing $S/2^m$ can only remove factors of two. This proves both divisibility theorems, including $m=1$. Taking $m=p$ and applying Carlitz at $k=p-1$ gives the prime classification. Lean defines the Euler polynomial by the finite centered expansion in Carlitz’s equation (1.5). The generating-function derivation here identifies that definition with the OEIS convention. [Carlitz, p. 35](https://doi.org/10.1017/S0027763000018043)

At $n=553$, $m=1105=5\cdot13\cdot17$. The numbers $4$, $12$, and $16$ each divide $1104$. All three primes are $1$ modulo $4$, so each divides $C_{1104}$. Their coprimality and the cube criterion give $1105^3\mid a(553)$. The Solution checks this example directly from the theorems. [Moses’s example in A292911](https://oeis.org/A292911)

## Reproduction and credit

Run `lake build` with the committed toolchain and manifest. The repository workflow runs Palomar’s full mechanical preflight, including Comparator and the independent NanoDa checker. DhruRules maintains this Apache-2.0 project. Codex developed the finite-sum proof and the sequence applications, wrote the Lean proofs, and ran the checks. Historical priority for the sequence specializations remains open. [Formalization metadata](formalization.yaml)
