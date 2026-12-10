# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kemp–Ramgoolam conjectures on degeneracy graph determinants and monomial bases

## Original statement

    For each pair $p<q$ in $V_i$ with the same parent, truncate $T$ to the two vertices $p,q$ and all their descendants, retaining the edges among those vertices. Let $e(i,p,q)$ be the number of tails $(d_{i+1},\dots,d_L)$, with $1\le d_j\le d_j^{\max}$, for which both $p$ and $q$ survive in the truncated graph. At $i=L$ the empty tail contributes one.
    
    Prove that $M$ is square, that every $e(i,p,q)$ is positive, and that for any ordering of the exponent columns its determinant is
    $$
    \det M=\pm\prod_{i=1}^{L}\ \prod_{\substack{p,q\in V_i,\ p<q\\p,q\text{ have the same parent}}}
       \bigl(x_p^{(i)}-x_q^{(i)}\bigr)^{e(i,p,q)}.
    $$
    
    Let $A$ be any commutative complex algebra with a basis $(P_b)_{b\in V_L}$ of orthogonal idempotents summing to $1$. Define
    $$
    C_i=\sum_{a\in V_i}x_a^{(i)}\sum_{\substack{b\in V_L\\a_i(b)=a}} P_b,\qquad
    C^m=\prod_{i=1}^{L}C_i^{m_i}.
    $$
    Prove that $(C^m)_{m\in\mathcal M(T)}$ is a basis of $A$ and that the two changes of basis are
    $$
    C^m=\sum_{b\in V_L}M_{b,m}P_b,\qquad
    P_b=\sum_{m\in\mathcal M(T)}(M^{-1})_{m,b}C^m.
    $$

## Source or original work

    Garreth Kemp and Sanjaye Ramgoolam, Gauge-string duality, monomial bases and graph determinants, arXiv:2603.05259v2 (7 March 2026). arXiv:2603.05259v2, §3.1–3.2, pp. 12–13, (3.1)–(3.6), and §6, pp. 22–24, (6.7)–(6.12). The projector expansions are in §2.3, p. 11, (2.27).

## Definitions and assumptions

    Let $L\ge 1$ and let $T$ be a finite rooted tree with layers $V_0,\dots,V_L$, where $V_0$ consists of one root and every vertex in layers $0,\dots,L-1$ has a child. Write $D_i=|V_i|$ and assume $D_1<\cdots<D_L$. Give each layer a linear order. Each vertex $p\in V_i$ for $i\ge1$ has a label $x_p^{(i)}\in\mathbb C$, and distinct vertices with the same parent have distinct labels.
    
    For a threshold tail $d_{i+1},\dots,d_L$, define the surviving vertices in $V_i$ recursively. All vertices of $V_L$ survive. A vertex of $V_j$ survives when at least $d_{j+1}$ of its children survive in $V_{j+1}$. Write $S^{(i)}_{d_{i+1},\dots,d_L}$ for the resulting set in $V_i$. For $j\ge1$, let $d_j^{\max}$ be the largest number of children of a vertex in $V_{j-1}$.
    
    For each tuple $1\le d_i\le d_i^{\max}$ for $2\le i\le L$, take the exponent tuples $m=(m_1,d_2-1,\dots,d_L-1)$ with $0\le m_1<|S^{(1)}_{d_2,\dots,d_L}|$. Let $\mathcal M(T)$ be the union of these exponent tuples. For $b\in V_L$, write $a_i(b)$ for its ancestor in $V_i$, with $a_L(b)=b$. The matrix with leaf rows and exponent columns has entries
    $$
    M_{b,m}=\prod_{i=1}^{L}\bigl(x_{a_i(b)}^{(i)}\bigr)^{m_i}.
    $$
