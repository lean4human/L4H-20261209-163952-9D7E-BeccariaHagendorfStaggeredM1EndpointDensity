# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Beccaria–Hagendorf endpoint-density conjecture for the open staggered M1 chain

## Original statement

    Consider the open supersymmetric $M_1$ fermion chain of length $N=3n$ with staggering II. For every integer $n\ge 1$, every nonzero real $y$, and every nonzero state $\psi$ satisfying $H(y)\psi=0$, is it true that
    
    $$
    \rho_{\psi}^{(N)}(y)=y^{-2}\rho_{\psi}^{(1)}(y)
    $$
    
    where $\rho_{\psi}^{(j)}(y)$ is the occupation probability at site $j$ in the state $\psi$?

## Source or original work

    Matteo Beccaria and Christian Hagendorf, A staggered fermion chain with supersymmetry on open intervals, arXiv:1206.4194v2 (22 August 2012), J. Phys. A: Math. Theor. 45 (2012), 365201. DOI 10.1088/1751-8113/45/36/365201. §3.2.3, p. 13 (printed and PDF), paragraph beginning “As similar pattern is found by probing if a particle is present on the last site.” The model and staggering II are defined in §2.1, pp. 2–4, especially Eq. (2). The normalized density is defined in §3.1.3, p. 9.

## Definitions and assumptions

    The Hilbert space has an orthonormal basis of occupation words on sites $1,\dots,N$ with no adjacent occupied sites. Sites $0$ and $N+1$ are fixed empty, so $P_0=P_{N+1}=1$. For staggering II the couplings are
    
    $$
    \lambda_{3p-2}=\lambda_{3p-1}=y,\qquad \lambda_{3p}=1,\qquad 1\le p\le n
    $$
    
    The annihilator $c_j$ erases an occupied site $j$ with sign $(-1)^{m_j}$, where $m_j$ counts occupied sites strictly to the left of $j$, and gives zero when $j$ is empty. Define the number operator, the empty-site projector and the dressed annihilator by
    
    $$
    \hat n_j=c_j^\dagger c_j,\qquad P_j=1-\hat n_j,\qquad d_j=P_{j-1}c_jP_{j+1}
    $$
    
    The supercharge and Hamiltonian are
    
    $$
    Q(y)=\sum_{j=1}^{N}\lambda_j d_j,\qquad H(y)=Q(y)Q(y)^\dagger+Q(y)^\dagger Q(y)
    $$
    
    Here $\dagger$ is the Hilbert-space adjoint. For $\psi\ne 0$ the normalized occupation probability is
    
    $$
    \rho_{\psi}^{(j)}(y)=\frac{\langle\psi,\hat n_j\psi\rangle}{\langle\psi,\psi\rangle}
    $$
