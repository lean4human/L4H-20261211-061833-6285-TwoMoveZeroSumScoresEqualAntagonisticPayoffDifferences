# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zero-sum scores and antagonistic payoffs in two-move subtraction games

## Original statement

    Prove or disprove that for every two-element subtraction set $S=\{s_2,s_1\}$ with $0<s_2<s_1$ and every nonnegative integer heap size $h$, the zero-sum score equals the first player's cumulative payoff minus the second player's cumulative payoff under antagonistic tie-breaking by both players.
    $$
    o_{\mathrm{zs}}(h)=o_{\mathrm{AvA}}^1(h)-o_{\mathrm{AvA}}^2(h).
    $$

## Source or original work

    Anjali Bhagat, Tanmay Kulkarni, Urban Larsson, and Divya Murali, Tie-breaking in self interest cumulative subtraction games, arXiv version two. Section Five, page twelve, Conjecture Fifteen.

## Definitions and assumptions

    The players alternate removing an allowed number of tokens from one heap. The legal moves at heap size $h$ are $S(h)=\{s\in S\mid s\le h\}$. If there is no legal move, the zero-sum score and both continuation payoffs are zero.
    
    In zero-sum play, the first player's removals add to a common score and the second player's removals subtract from it. The optimal score from the current mover's perspective is an integer. At a nonterminal heap it is
    $$
    o_{\mathrm{zs}}(h)=\max_{s\in S(h)}\bigl(s-o_{\mathrm{zs}}(h-s)\bigr).
    $$
    
    In self-interest play with both players antagonistic, the pure subgame-perfect equilibrium payoff pair is ordered as current mover and opponent. At a nonterminal heap, a legal move $s$ yields the candidate pair
    $$
    \bigl(s+o_{\mathrm{AvA}}^2(h-s),\,o_{\mathrm{AvA}}^1(h-s)\bigr).
    $$
    Choose a candidate with the largest first coordinate, and among those candidates choose the smallest second coordinate. The subtraction in the conjecture is taken in $\mathbb{Z}$.
