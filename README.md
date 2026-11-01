# Light 3-stars and light pairs of faces in plane graphs of minimum face size five in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

A Lean 4 / Mathlib formalization of Theorems 1.1 and 1.3 of T. Madaras, *On the structure of plane
graphs of minimum face size 5*, Discuss. Math. Graph Theory 24 (2004) 403–411
([doi:10.7151/dmgt.1239](https://doi.org/10.7151/dmgt.1239)).

| Lean (namespace `MadarasTheorem`) | Statement |
|---|---|
| `light_star3` | In every plane map of a finite simple graph of minimum degree at least three whose faces all have length at least five, some vertex `x` of degree three has three distinct neighbours `a, b, c` with `deg a = deg b = 3` and `deg c ≤ 4`. |
| `light_pair` | In the same setting, some face of length five shares an edge with a face of length at most six such that all vertices of both faces have degree at most nine: some dart `d` lies on a face of length five, its reverse lies on a face of length at most six, and the tails of all darts of both faces have degree at most nine. |

In particular the star `K₁,₃` is light in this class, with degree sum at most `13` (Corollary 1.2).
The bounds `3` and `4` are best possible; the example is not formalized. The article assumes
3-connectedness; here neither connectivity nor 3-connectedness is assumed. Faces are then orbits of
the face permutation, and in `light_pair` the two faces may coincide (a face may lie on both sides
of an edge when the graph is not 2-connected).

## Planarity

As in the registered entry
[Kuratowski's theorem](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-15-000018&version=1):
a *plane map* is a rotation system of the darts of `G` of Euler defect `0`. The definitions, from
`numClasses` to `PlaneMap`, are copied verbatim from that entry's `Challenge.lean`. Faces are the
cycles of `rot * dartSymm`; "every face has length at least five" means that no power
`(rot * dartSymm)^k` with `1 ≤ k ≤ 4` fixes a dart.

## The proof

### Theorem 1.1

Discharging on the rotation system (`Madaras/Discharging.lean`), with charges `deg v − 4` and
`ℓ − 4`, whose total is `−8 K < 0` (two thirds of the dart-level Euler formula of
[`jtraverso/kotzig-light-edges`](https://github.com/jtraverso/kotzig-light-edges)):

- every face gives each corner at a `3`-vertex the weight `w(a, b)`, where `a` and `b` are the
  degrees of the two neighbours of that vertex along the face, capped at five:

  | `w` | `3` | `4` | `≥ 5` |
  |---|---|---|---|
  | `3` | `1/5` | `1/4` | `3/10` |
  | `4` | `1/4` | `1/2` | `1/4` |
  | `≥ 5` | `3/10` | `1/4` | `2/15` |

- every vertex of degree at least five gives `1/5` to each `3`-neighbour.

A face of length `5`, `6` or `7` gives at most `ℓ − 4` (exhaustive check over the cyclic degree
sequences, `Madaras.face5_check`, `face6_check`, `face7_check`, by `decide`); a longer face does,
because every weight is at most `1/2`. Vertices of degree at least four keep a nonnegative charge.
A `3`-vertex none of whose neighbour triples is `(3, 3, ≤ 4)` receives at least `1`
(`Madaras.vertex_check`, by `decide`). Unlike the article, no charge moves between `3`-vertices,
so each check only looks at the faces around one vertex or one face.

## Files

- [`MadarasChallenge.lean`](MadarasChallenge.lean): the definitions and the statement; it imports
  only Mathlib.
- [`MadarasSolution.lean`](MadarasSolution.lean): the same definitions, the plane map sent to the
  Kuratowski library (`toLib`) and the theorem.
- `Madaras/Local.lean` (the weights and the `decide` checks), `Madaras/Discharging.lean`
  (Theorem 1.1), `Madaras/Faces.lean` (Theorem 1.3), `Madaras/Main.lean`.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml).

## Dependencies

- [`jtraverso/lebesgue-light-stars`](https://github.com/jtraverso/lebesgue-light-stars) @ `76c43b6`
  ([PALOMAR-2026-11-01-000025](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000025&version=1)),
  pinned, and through it the registered entries
  [Borodin's light triangles](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000024&version=1)
  (`c85ca2e`), [Kotzig's light edges](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000023&version=1)
  (`0e9f2a2`) and [Kuratowski's theorem](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-15-000018&version=1)
  (`696ec89`).

### Theorem 1.3

A second discharging (`Madaras/Faces.lean`) with charges `2 deg v − 6` and `ℓ − 6` (total `−12 K`).
Every vertex gives its whole charge to its corners, `2 − 6 / deg v` each. Call a face *poor* if it
has length five, all its vertices have degree at most five and at most one of them has degree at
least four. Every face gives `1/5` across each of its edges to the face on the other side when that
face is poor. Without the light pair:

- two poor faces are never adjacent, so a poor face receives exactly `1` and keeps the charges of
  its corners;
- at a corner of degree three the faces across its two sides are adjacent, so at most one of them
  is poor; at a corner of degree at least six neither is; hence every corner of a face of length at
  least seven keeps at least `−1/10`, and the face stays nonnegative;
- a face of length five or six next to a poor face has a vertex of degree at least ten, whose corner
  (at least `7/5`) pays for the others; a non-poor face of length five with no poor neighbour has a
  vertex of degree at least six or two of degree at least four.

This replaces the article's Rules 1–2, and it does not use Theorem 1.1.

## Not included

The sharpness examples and Corollary 1.4 of the article.

## Checks

Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`:

```
lake exe cache get
lake build
```

No `sorry`; `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound`; the
elaborated statements and definitions of `MadarasChallenge.lean` and `MadarasSolution.lean` are
identical (`pp.all`).

The Lean development is AI-written under the author's direction (see `formalization.yaml`).
