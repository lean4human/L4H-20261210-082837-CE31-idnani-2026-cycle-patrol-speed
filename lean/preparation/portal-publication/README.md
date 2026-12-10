# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Idnani’s expected cover time infimum for cycle patrols

## Original statement

    For each integer $n\ge 3$, determine the infimum of the expected cover time over the admissible deterministic schedules on $C_n$ and decide whether any schedule attains it.
    
    Show that $n-1<\mathbb{E}_p[T_{\mathrm{cover}}]<\infty$ for every admissible schedule $p$ and that
    $$
    \inf_{p\in\mathcal{P}} \mathbb{E}_p[T_{\mathrm{cover}}]=n-1,
    $$
    where $\mathcal{P}$ is the class of admissible schedules defined below.

## Source or original work

    Kiyan Idnani, Last-Coverage Probabilities of Random Walks on Cycle Graphs for Symmetric, Biased, and Time-Dependent Walks, arXiv:2610.15115v1 (10 October 2026). DOI 10.48550/arXiv.2610.15115. §6.2, fifth bullet, “Optimal patrol schedule design,” p. 20, expected-cover-time objective. §§2.1–2.2, pp. 3–4, cycle size, starting vertex, the time-dependent model, admissibility and cover time.

## Definitions and assumptions

    Label the vertices of $C_n$ by $\mathbb{Z}/n\mathbb{Z}$, with $+1$ clockwise. Start at $X_0=0$. A deterministic schedule is a sequence $p=(p(t))_{t\ge 0}$ with $p(t)\in[0,1]$. At each integer time $t\ge 0$ the walk moves from $X_t$ to $X_t+1$ with probability $p(t)$ and to $X_t-1$ with probability $1-p(t)$. The increments are independent.
    
    A schedule is admissible when there exists a real $c>0$ such that $c\le p(t)\le 1-c$ for every $t\ge 0$. The margin $c$ may depend on the schedule. The cover time $T_{\mathrm{cover}}$ is the first time at which $X_0,\ldots,X_t$ have visited every vertex, with value $+\infty$ if this never occurs. The expectation is taken under the product law of the increments.
