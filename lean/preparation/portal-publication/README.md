# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Pelekis’s conjecture on cycle maximality for orientation-count entropy

## Original statement

    Let $n\ge 3$ be an integer and let $\mathcal G_n=\mathcal D_{n,n,2}$ be the class of loopless multigraphs with $n$ vertices and exactly $n$ edges counted with multiplicity. In each $G\in\mathcal G_n$, orient every edge independently toward one of its two endpoints, each with probability $1/2$. Let $X_G$ count the vertices with positive in-degree, and write $C_n$ for the cycle on $n$ vertices.
    
    Is it true that for every $n\ge 3$ and every $G\in\mathcal G_n$,
    $$
    \mathrm H(X_G)\le \mathrm H(X_{C_n})?
    $$

## Source or original work

    Christos Pelekis, “On the Shannon entropy of the number of vertices with zero in-degree in randomly oriented hypergraphs”, arXiv:1808.04166v1 (2018). Christos Pelekis, “On the Shannon entropy of the number of vertices with zero in-degree in randomly oriented hypergraphs”, Le Matematiche 74(1) (2019), pp. 119–130. DOI 10.4418/2019.74.1.8. §1, unnumbered conjecture immediately after Theorem 1.5 in arXiv:1808.04166v1, p. 4, and in the paragraph following Theorem 1.5 in the journal, printed p. 123 (PDF p. 5).

## Definitions and assumptions

    Parallel edges and isolated vertices are allowed. Each occurrence of a parallel edge makes its own independent choice. On vertex set $\mathbb Z/n\mathbb Z$, the cycle $C_n$ has the edge $\{i,i+1\}$ for each $i$. Shannon entropy in bits is $\mathrm H(X)=-\sum_{k=0}^{n}p_k\log_2 p_k$, where $p_k=\Pr(X=k)$ and $0\log_2 0=0$.
