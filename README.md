# The first integers dividing the total digit sum of all smaller positive integers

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Debapriyay Mukhopadhyay on integers dividing the total digit sum of all smaller positive integers

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A316/A316312.seq

Paper 6b2f198bfe0c2a492dda9e05 / 3 / root

SHA-256: a8d3bcca0fad7e2724cc163c23c9235bca18228842b0371fa9c3ea7caf71fce4

Debapriyay Mukhopadhyay, OEIS A316312, revision forty two, lines two through five, displayed data and membership test.

%S A316312 1,3,5,7,9,12,15,20,27,40,45,60,63,80,81,100,180,181,300,360,363,500,
%T A316312 540,545,700,720,727,900,909,912,915,1137,1140,1200,1500,1560,1563,
%U A316312 2000,2700,2720,2727,4000,4500,4540,4545,6000,6300,6360,6363,8000,8100,8180
%N A316312 Numbers k such that the sum of the digits of the numbers 1, 2, 3, ... up to (k - 1) is divisible by k.
