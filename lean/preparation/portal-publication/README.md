# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The first integers dividing the total digit sum of all smaller positive integers

## Original statement

    The first $52$ positive integers dividing the total decimal digit sum of all smaller positive integers, in increasing order, are
    
    $1, 3, 5, 7, 9, 12$  
    $15, 20, 27, 40, 45, 60$  
    $63, 80, 81, 100, 180, 181$  
    $300, 360, 363, 500, 540, 545$  
    $700, 720, 727, 900, 909, 912$  
    $915, 1137, 1140, 1200, 1500, 1560$  
    $1563, 2000, 2700, 2720, 2727, 4000$  
    $4500, 4540, 4545, 6000, 6300, 6360$  
    $6363, 8000, 8100, 8180$

## Source or original work

    Debapriyay Mukhopadhyay gave the initial list and Felix Fröhlich extended it. Henry Bottomley supplied a longer table.

## Definitions and assumptions

    For $k\ge 1$ an integer, let $s(j)$ be the sum of the ordinary decimal digits of $j$ and put $T(k)=\sum_{j=1}^{k-1}s(j)$, with $T(1)=0$. Call $k$ a member if $k\mid T(k)$.
