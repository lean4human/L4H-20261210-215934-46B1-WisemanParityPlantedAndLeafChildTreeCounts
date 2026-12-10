# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wiseman’s rooted-tree counting question for OEIS A007562

## Original statement

    Gus Wiseman asks whether two rooted-tree counts agree for every positive integer $n$. Show that the literal planted count $a_{\mathrm{pl}}(n)$ equals the leaf-child count $b(n)$ for $n\ge 2$, that at $n=1$ we have $a_{\mathrm{pl}}(1)=0$ and $a(1)=b(1)=1$, and that the normalized count satisfies $a(n)=b(n)$ for every $n\ge 1$.

## Source or original work

    Gus Wiseman, “Open Problems,” OeisWiki user page, revision 1666467 dated 26 August 2025, item A007562.

## Definitions and assumptions

    All trees have $n$ vertices and are counted up to root-preserving isomorphism, with no order on children. Depth is measured in edges from the root. The plant is the root and is included in the vertex count.
    
    The count $a_{\mathrm{pl}}(n)$ requires the root to have exactly one child and each nonroot, nonleaf vertex of even depth to have degree two in the underlying tree. The normalized count $a(n)$ requires each even-depth vertex, including the root, to have at most one child. This includes the singleton under the OEIS convention.
    
    The count $b(n)$ requires each nonleaf vertex to have at least one immediate child that is a leaf. A leaf is a vertex with no children.
