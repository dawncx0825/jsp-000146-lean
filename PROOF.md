# Erdős Problem 145 (JSP-000146): moments of gaps between squarefree numbers

**Theorem.** Let $s_0<s_1<\dots$ be the squarefree numbers. For every real $\alpha\ge0$ the limit
$$\lim_{x\to\infty}\frac1x\sum_{s_n\le x}(s_{n+1}-s_n)^\alpha$$
exists (and is finite).

This is the Formal Conjectures statement `Erdos145.erdos_145`, proved in Lean 4 (v4.34.1, Mathlib
`d13f23b7`) in `erdos145-lean/` with only the axioms `propext`, `Classical.choice`, `Quot.sound`.
The note follows the Lean proof step by step; file and lemma names are given in brackets.

The only deep input is an abc-strength lower bound for the radical of a product of consecutive
integers, which is proved in Lean in openai/math (Vojta's linear-forms result) and specialised to
consecutive integers by Peilin Liu in `JSP777/Bound.lean`:

> **(Langevin bound)** [`Consecutive.bound`] For fixed $k\ge2$ and $0<\eta\le1$ there is $A$ such
> that for all large $n$, with $F_k(n)=n(n+1)\cdots(n+k-1)$,
> $$(k-1-\eta)\log n\le \log\operatorname{rad}F_k(n)+A.$$

Write $g_n=s_{n+1}-s_n$ and $K_n=g_n-1$ (the number of non-squarefree integers strictly inside the
gap). Recall $s_{n+1}\le 2s_n$, so a gap starting at $s_n\le x$ lies below $2x$.

## 1. Reduction (Erdős 1951) [`Main.lean`, adapted from E. Yoo's `erdos_145_le_two`]

For each fixed $d$, the density $c_d=\lim_x \#\{n: s_n\le x,\ g_n=d\}/x$ exists
[`exists_gap_density`, E. Yoo]. Split the sum at a height $D$:
$$\frac1x\sum_{s_n\le x}g_n^\alpha=\sum_{d<D}\frac{\#\{s_n\le x:g_n=d\}}{x}d^\alpha+\frac1x\sum_{s_n\le x,\ g_n\ge D}g_n^\alpha .$$
The first part converges. For the second, $g^\alpha\le g^k$ with $k=\lceil\alpha\rceil$, so it is enough
to prove the **uniform power tail**: for every $k$ and $\varepsilon>0$ there are $D$ and $X_0$ with
$$\frac1x\sum_{s_n\le x,\ g_n\ge D}g_n^k\le\varepsilon\qquad(x\ge X_0).\tag{T}$$
Then the averages form a Cauchy family as $x\to\infty$, hence converge. Erdős proved (T) for $k=2$
unconditionally; for general $k$ we use abc as follows.

## 2. Large primes are rare in short blocks [`Block.lean`, `block_bound`]

Fix $\delta>0$, integers $R,L\ge2$ with $R\delta\ge2$. **Claim:** for all large $x$, every block
$m,m+1,\dots,m+L-1$ with $1\le m\le3x$ has at most $R$ elements divisible by $p^2$ for some prime
$p>x^\delta$.

*Proof.* Suppose $R+1$ positions $j$ have such primes $p_j$. For large $x$, $p_j>x^\delta>L$, so the
$p_j$ are distinct (one prime divides at most one element of a block shorter than it). Then
$\prod p_j\cdot\operatorname{rad}F_L(m)$ divides $F_L(m)\le(2m)^L$ (each $p_j^2\mid F_L(m)$ while only
$p_j$ divides the radical), so
$$\log\operatorname{rad}F_L(m)\le L\log(2m)-(R+1)\delta\log x .$$
With the Langevin bound ($\eta=1/2$) this gives $(L-\tfrac32)\log m\le L\log 2m-(R+1)\delta\log x+A$,
i.e. $(R+1)\delta\log x\le\tfrac32\log m+L\log2+A\le \tfrac32\log(3x)+O(1)$, impossible for large $x$
since $(R+1)\delta>2>\tfrac32$. Small $m$ (below the threshold of the Langevin bound) contribute a
bounded quantity and are absorbed in the same way. $\square$

## 3. A long gap has many medium primes [`MidCount.lean`, `mid_count`]

Take $L=64R$ and suppose the block property of §2 holds at $x$. Let $s_n+K_n\le3x$ with
$K=K_n\ge\max(L,64)$. Every one of the $K$ integers $s_n+h$ ($1\le h\le K$) is non-squarefree, so it
is divisible by $p^2$ for some prime $p$. Then
* primes $p\le K/16$: at most $\sum_{p\le K/16}(K/p^2+1)\le \tfrac{11}{18}K+\tfrac{K}{16}$ positions;
* primes $p>x^\delta$: splitting $[1,K]$ into $\lceil K/L\rceil$ blocks of length $L$, at most
  $R\lceil K/L\rceil\le K/32$ positions.

Hence at least $K/4$ positions $h$ have $p^2\mid s_n+h$ for a prime $K/16<p\le x^\delta$. In particular
such a prime exists, so $K<16x^\delta$.

## 4. Counting gaps in a dyadic range [`Comb.lean`, `CountDyadic.lean`, `count_dyadic`]

Let $Z\ge1$, $T\ge2048$, $J\ge1$ with $8J\le T$, and let $X$ be a set of indices $n$ with $s_n\le x$,
$T\le K_n<2T$ and at least $T/4$ "good" pairs $(h,p)$: $1\le h\le K_n$, $p$ prime, $K_n/16<p\le Z$,
$p^2\mid s_n+h$. Then
$$|X|\le J!\Big(\frac8T\Big)^J\big(x\,64^J+(2TZ)^J\big).$$

*Proof.* For each $n$ pick one good prime per good position; distinct positions in one gap get
distinct primes: if $p^2$ divided both $s_n+u$ and $s_n+v$ with $u<v\le2T$, then $p^2\mid v-u<2T$, but
$p>T/16\ge128$ gives $p^2>T^2/256\ge8T$ (`sq_dvd_two_false`). So each $n$ has a set $G_n$ of at least $T/4$ pairs $(h,p)$ with
distinct primes, inside the universe $U=\{1,\dots,2T\}\times\{p\le Z\}$. Double count pairs
$(n,S)$ with $S\subseteq G_n$, $|S|=J$ [`card_mul_choose_le`]:
$$|X|\binom{\lceil T/4\rceil}{J}\le\sum_{S\subseteq U,\ |S|=J}\#\{n\in X:S\subseteq G_n\}.$$
For a fixed $S$ with distinct primes, the conditions $p^2\mid s_n+h$ fix $s_n$ modulo
$\prod_{(h,p)\in S}p^2$ (Chinese remainder theorem), so at most $x\prod p^{-2}+1$ values $s_n\le x$
qualify [`card_filter_sq_dvd_le`]. Summing, with $\sum_{(h,p)\in U}p^{-2}\le 2T\sum_{p>T/16}p^{-2}\le64$
and $|U|\le2TZ$ [`sum_powersetCard_prod_le`]:
$$\sum_S\Big(x\prod_{(h,p)\in S} p^{-2}+1\Big)\le x\Big(\sum_{U}p^{-2}\Big)^J+|U|^J\le x\,64^J+(2TZ)^J,$$
while $\binom{\lceil T/4\rceil}{J}\ge (T/4-J)^J/J!\ge (T/8)^J/J!$ because $8J\le T$. Dividing gives the
claim. $\square$

## 5. The uniform power tail (T) [`Tail.lean`, `uniform_power_tail`]

Fix $k$, $\varepsilon$. Put $J=k+2$, $\delta=1/(4(2k+3))$, $R=8(2k+3)$ (so $R\delta=2$), $L=64R$,
$Z=x^\delta$. Choose $i_0$ with $2^{i_0}\ge2048+8J+L+64$ and $(1/4)^{i_0}\le\varepsilon/(4A_1)$, and set
$D=2^{i_0}+1$; take $x$ large enough for §2.

Every $n$ with $s_n\le x$, $g_n\ge D$ has $K_n\ge2^{i_0}$; put it in level $i=\lfloor\log_2K_n\rfloor\ge i_0$.
By §3 the hypothesis of §4 holds with $T=2^i$, and $2^i\le K_n<16Z$, so only levels $i<16Z$ occur.
With $g_n\le 2^{i+1}$, §4 gives for level $i$ [`level_sum_le`]:
$$\sum_{n\text{ in level }i}g_n^k\le(2^{i+1})^k|X_i|\le A_1\,x\,4^{-i}+A_2\,(2^i)^kZ^{J},$$
$A_1=2^kJ!\,512^J$, $A_2=2^kJ!\,16^J$. Summing over $i_0\le i\le16Z$, using $2^i<16Z$ in non-empty levels:
$$\sum_{s_n\le x,\ g_n\ge D}g_n^k\le A_1x\frac{4^{-i_0}}{3/4}+17Z\cdot A_2(16Z)^kZ^{k+2}
\le\frac\varepsilon3x+17\cdot16^kA_2\,x^{1/4},$$
since $Z^{2k+3}=x^{\delta(2k+3)}=x^{1/4}$. For large $x$ the last term is $\le\frac\varepsilon2x$, giving (T). $\square$

Together with §1 this proves the theorem for every $\alpha\ge0$.

## Credits

* abc / Vojta linear forms in Lean: openai/math (commit 0a7d702), Apache-2.0.
* Langevin bound for consecutive integers in Lean: Peilin Liu, `peilinliu66-dev/jsp-000737-lean`
  (`JSP777/Bound.lean`), Apache-2.0.
* Gap densities, prime-square tail and the $0\le\alpha\le2$ assembly: Eonwoo Yoo,
  `yooeonwoo/erdos-145-squarefree-gaps-lean`, Apache-2.0; the reduction is Erdős (1951).
* Statement and definitions: Formal Conjectures (Google DeepMind), Erdős Problem 145.
* New here: §§2–5 and the extension of the assembly to all $\alpha\ge0$.
