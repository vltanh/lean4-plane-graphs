# PlaneGraphs

A Lean 4 library of straight-line drawings of graphs in the plane, built on Mathlib and on the
Jordan curve theorem of [ContinuumTheory](https://github.com/vltanh/lean4-continuum-theory):

- straight-line plane drawings, the polygons of their cycles as Jordan curves, and the drawing near
  a vertex (directions, the counterclockwise order of the neighbours, gaps, rotations);
- the theorem on theta curves for the inside of a simple closed curve in the plane;
- cactus graphs: their characterization, their splits at bridges and cycles, and the absence of
  subdivisions of `K₅` and `K₃,₃`;
- regular drawings of finite cactus graphs inside any wedge, their outer face walk, and the contour
  at distance `ε` along it, a Jordan curve around the drawing with cross-cuts through the bridges
  and through the pairs of edges of a cycle.

**Status.** Every result below is proved. The library builds with no `sorry` and no axiom beyond
Lean's standard [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound); [`scripts/Audit.lean`](scripts/Audit.lean) checks this for
every declaration and fails otherwise.

**Not formalized.** Fáry's theorem and Kuratowski's theorem for planar graphs in general; regular
drawings and contours of graphs other than cactus graphs.

## Results

Notation and conventions:

- the plane is `ℂ`; a straight-line plane drawing `D : G.PlaneDrawing` ([`SimpleGraph.PlaneDrawing`](PlaneGraphs/Drawing/Defs.lean#L23)) places
  the vertices at distinct points `D.pos v` and each edge on the segment between the points of its
  ends, so that a segment contains no other vertex and two segments meet at most in a common end;
  [`SimpleGraph.PlaneDrawing.image`](PlaneGraphs/Drawing/Basic.lean#L45) is the union of the points and the segments;
- the inside ([`Set.inside`](PlaneGraphs/Topology/Inside.lean#L41)) of a set `J` is the set of the points off `J` whose component in
  the complement of `J` is bounded, and the outside ([`Set.outside`](PlaneGraphs/Topology/Inside.lean#L45)) the set of those whose component
  is unbounded, as in HOL Light; [`SimpleGraph.PlaneDrawing.inside`](PlaneGraphs/Drawing/Cycle.lean#L137) `c` is that of the polygon of a
  cycle `c`, the union of the segments of its edges;
- a drawing is regular ([`SimpleGraph.PlaneDrawing.IsRegular`](PlaneGraphs/Drawing/Cycle.lean#L184)) when no point of it lies inside a cycle, as in Dinitz, Karzanov and Lomonosov (1976, Section 7);
- a cactus ([`SimpleGraph.IsCactus`](PlaneGraphs/Cactus/Defs.lean#L33)) is a connected graph in which every edge lies on at most one
  cycle;
- [`SimpleGraph.PlaneDrawing.nextCCW`](PlaneGraphs/Drawing/Local.lean#L144) `v u` is the neighbour of `v` after `u` counterclockwise, and the gap
  [`SimpleGraph.PlaneDrawing.gap`](PlaneGraphs/Drawing/Local.lean#L235) `v u r` the open sector of radius `r` at `v` between the edges to `u` and to
  it; the face permutation ([`SimpleGraph.PlaneDrawing.facePerm`](PlaneGraphs/Cactus/Tour.lean#L79)) maps the dart `(u, v)` to
  `(v, nextCCW v u)`;
- a dart `(u, v)` is inner ([`SimpleGraph.PlaneDrawing.IsInnerDart`](PlaneGraphs/Cactus/Tour.lean#L57)) when a small gap at `v` after the edge to
  `u` lies inside a cycle through the edge, and outer otherwise; an outer face walk
  ([`SimpleGraph.PlaneDrawing.OuterTour`](PlaneGraphs/Cactus/Tour.lean#L65)) lists the outer darts once each, in the order of the face permutation;
- the contour at distance `ε` ([`SimpleGraph.PlaneDrawing.contour`](PlaneGraphs/Cactus/Contour/Defs.lean#L81)) follows an outer face walk: for each
  outer dart the segment parallel to its edge at distance `ε` on its right, and at each vertex the
  corner point of two such segments or an arc of radius `ε` around the vertex;
- [`Complex.openWedge`](PlaneGraphs/Cactus/Wedge.lean#L72) `p d θ δ` is the open wedge at `p` around the direction of `d`, of opening angle `θ`
  and radius `δ`.

Modules are relative to [`PlaneGraphs/`](PlaneGraphs). The Source column names the works whose notions a
result uses; the arguments are described in the module docstrings and under [Method](#method).

### Drawings, cycles and the plane

| Theorem | Lean | Source | Module |
| --- | --- | --- | --- |
| The polygon of a path is an arc between the points of its ends; the polygon of a cycle is a simple closed curve, the image of the circle under an injective continuous map | [`SimpleGraph.PlaneDrawing.isArc_polygon`](PlaneGraphs/Drawing/Cycle.lean#L80), [`SimpleGraph.PlaneDrawing.exists_circle_polygon`](PlaneGraphs/Drawing/Cycle.lean#L129) | | [`Drawing/Cycle`](PlaneGraphs/Drawing/Cycle.lean) |
| The inside of a cycle is a bounded connected open set and its outside an unbounded one, each with the polygon as its frontier | [`SimpleGraph.PlaneDrawing.isConnected_inside`](PlaneGraphs/Drawing/Cycle.lean#L160), [`SimpleGraph.PlaneDrawing.frontier_inside`](PlaneGraphs/Drawing/Cycle.lean#L166), [`SimpleGraph.PlaneDrawing.not_isBounded_outside`](PlaneGraphs/Drawing/Cycle.lean#L175) | Jordan curve theorem | [`Drawing/Cycle`](PlaneGraphs/Drawing/Cycle.lean) |
| Iterating the next neighbour counterclockwise from one neighbour of a vertex reaches every neighbour | [`SimpleGraph.PlaneDrawing.exists_iterate_nextCCW_eq`](PlaneGraphs/Drawing/Rotation.lean#L73) | | [`Drawing/Rotation`](PlaneGraphs/Drawing/Rotation.lean) |
| Near a vertex of a cycle, the two edges of the cycle cut a small disk into two sectors, one inside the cycle and one outside | [`SimpleGraph.PlaneDrawing.exists_diskSector_subset_inside`](PlaneGraphs/Drawing/Local.lean#L374) | | [`Drawing/Local`](PlaneGraphs/Drawing/Local.lean) |
| Drawings of two sets of vertices in disjoint regions, joined by segments that meet each region only at their ends, glue to a drawing of the union, regular when the parts are | [`SimpleGraph.IsPlaneOn.union`](PlaneGraphs/Drawing/OnSet.lean#L97), [`SimpleGraph.IsRegularOn.union`](PlaneGraphs/Drawing/OnSet.lean#L195) | | [`Drawing/OnSet`](PlaneGraphs/Drawing/OnSet.lean) |
| Theta curves: an arc across the inside of a simple closed curve `J` in the plane splits it into two connected open sets, bounded by the arc and the two arcs of `J` between its ends | [`Set.exists_split_inside_of_isSimpleClosedCurve`](PlaneGraphs/Topology/CrossCut.lean#L64) | | [`Topology/CrossCut`](PlaneGraphs/Topology/CrossCut.lean) |
| A set and its inside lie in every set that contains the set and whose complement is connected and unbounded; a point from which a ray avoids a set is not inside it | [`Set.inside_subset_of_compl`](PlaneGraphs/Topology/SectorComplement.lean#L37), [`Set.notMem_inside_of_ray`](PlaneGraphs/Topology/Cone.lean#L336) | | [`Topology/SectorComplement`](PlaneGraphs/Topology/SectorComplement.lean), [`Topology/Cone`](PlaneGraphs/Topology/Cone.lean) |

### Cactus graphs and their drawings

| Theorem | Lean | Source | Module |
| --- | --- | --- | --- |
| A connected graph is a cactus if and only if two cycles with distinct subgraphs share at most one vertex | [`SimpleGraph.isCactus_iff_subsingleton_inter`](PlaneGraphs/Cactus/Defs.lean#L107) | Harary, Uhlenbeck 1953 | [`Cactus/Defs`](PlaneGraphs/Cactus/Defs.lean) |
| A connected induced subgraph of a cactus is a cactus | [`SimpleGraph.IsCactus.induce`](PlaneGraphs/Cactus/Induce.lean#L20) | | [`Cactus/Induce`](PlaneGraphs/Cactus/Induce.lean) |
| A cactus has no subdivision of `K₅` and none of `K₃,₃` | [`SimpleGraph.IsCactus.isEmpty_subdivision_complete`](PlaneGraphs/Subdivision.lean#L364), [`SimpleGraph.IsCactus.isEmpty_subdivision_bipartite`](PlaneGraphs/Subdivision.lean#L372) | Kuratowski 1930 | [`Subdivision`](PlaneGraphs/Subdivision.lean) |
| A finite cactus has a regular drawing with a given vertex at a given point `p` and every other point of the drawing in a given open wedge at `p`, of any opening angle less than `π` and any radius | [`SimpleGraph.IsCactus.exists_isRegular_image_subset_openWedge`](PlaneGraphs/Cactus/Wedge.lean#L190); without the wedge: [`SimpleGraph.IsCactus.exists_isRegular`](PlaneGraphs/Cactus/Wedge.lean#L211) | Dinitz, Karzanov, Lomonosov 1976 | [`Cactus/Wedge`](PlaneGraphs/Cactus/Wedge.lean) |
| In a regular drawing, the two edges of a cycle at a vertex are consecutive counterclockwise, and the gap between them inside the cycle meets no point of the drawing | [`SimpleGraph.PlaneDrawing.IsRegular.exists_gap_subset_inside`](PlaneGraphs/Cactus/Defs.lean#L165) | Dinitz, Karzanov, Lomonosov 1976 | [`Cactus/Defs`](PlaneGraphs/Cactus/Defs.lean) |

### The outer face walk

| Theorem | Lean | Source | Module |
| --- | --- | --- | --- |
| In a regular drawing of a finite graph, the face permutation maps inner darts to inner darts | [`SimpleGraph.PlaneDrawing.IsRegular.isInnerDart_facePerm_iff`](PlaneGraphs/Cactus/Tour.lean#L243) | Edmonds 1960 | [`Cactus/Tour`](PlaneGraphs/Cactus/Tour.lean) |
| Both darts of a bridge are outer; in a regular drawing of a cactus, a dart of an edge of a cycle is outer if and only if the opposite dart is inner | [`SimpleGraph.PlaneDrawing.isOuterDart_of_isBridge`](PlaneGraphs/Cactus/Tour.lean#L266), [`SimpleGraph.PlaneDrawing.IsRegular.isOuterDart_iff_isInnerDart`](PlaneGraphs/Cactus/Tour.lean#L317) | | [`Cactus/Tour`](PlaneGraphs/Cactus/Tour.lean) |
| In a regular drawing of a finite cactus, the outer darts form a single orbit of the face permutation; with at least two vertices, the drawing has an outer face walk | [`SimpleGraph.PlaneDrawing.IsRegular.sameCycle_of_isOuterDart`](PlaneGraphs/Cactus/Tour.lean#L518), [`SimpleGraph.PlaneDrawing.IsRegular.nonempty_outerTour`](PlaneGraphs/Cactus/Tour.lean#L537) | Edmonds 1960; Mohar, Thomassen 2001 | [`Cactus/Tour`](PlaneGraphs/Cactus/Tour.lean) |

### The contour

For a regular drawing of a finite cactus with at least two vertices and an outer face walk `T`,
[`SimpleGraph.PlaneDrawing.IsRegular.exists_contourProperties`](PlaneGraphs/Cactus/Contour/Main.lean#L128) gives an `ε₀ > 0` such that for every `0 < ε < ε₀` the
contour at distance `ε` has the properties [`SimpleGraph.PlaneDrawing.ContourProperties`](PlaneGraphs/Cactus/Contour/Main.lean#L53). The
contour of a regular drawing of a cactus, the curve that bounds the drawing thickened and with the
insides of its cycles filled, with one side for each edge of a cycle and two for each other edge,
is that of Dinitz, Karzanov and Lomonosov (1976, Section 7); its construction and the proofs are
the library's own.

| Property | Lean | Module |
| --- | --- | --- |
| It is a simple closed curve, the image of the circle under an injective continuous map, and misses the drawing | [`SimpleGraph.PlaneDrawing.IsContourScale.isSimpleClosedCurve`](PlaneGraphs/Cactus/Contour/Simple.lean#L278), [`SimpleGraph.PlaneDrawing.IsContourScale.disjoint_image`](PlaneGraphs/Cactus/Contour/Simple.lean#L328) | [`Cactus/Contour/Simple`](PlaneGraphs/Cactus/Contour/Simple.lean) |
| Every point of it is within `ε` of the drawing; the drawing and the inside of every cycle lie inside it, and it lies outside every cycle | [`SimpleGraph.PlaneDrawing.IsContourScale.exists_image_near`](PlaneGraphs/Cactus/Contour/Inside.lean#L236), [`SimpleGraph.PlaneDrawing.IsContourScale.image_subset_inside`](PlaneGraphs/Cactus/Contour/Inside.lean#L459), [`SimpleGraph.PlaneDrawing.IsContourScale.inside_subset_inside`](PlaneGraphs/Cactus/Contour/Inside.lean#L557), [`SimpleGraph.PlaneDrawing.IsContourScale.contour_subset_outside`](PlaneGraphs/Cactus/Contour/Inside.lean#L529) | [`Cactus/Contour/Inside`](PlaneGraphs/Cactus/Contour/Inside.lean) |
| It is made of the offset segments of the outer darts and of arcs of radius `ε` around the vertices | the fields `offsetSeg_eq` and `cornerArc_subset` of the structure | [`Cactus/Contour/Main`](PlaneGraphs/Cactus/Contour/Main.lean) |
| Each vertex `v` has a point `markPoint v` on it, injective in `v`, and the segment from `v` to it meets the contour only there and the drawing only in `v` | [`SimpleGraph.PlaneDrawing.IsContourScale.segment_markPoint_inter_contour`](PlaneGraphs/Cactus/Contour/Mark.lean#L234), [`SimpleGraph.PlaneDrawing.IsContourScale.segment_markPoint_inter_image`](PlaneGraphs/Cactus/Contour/Mark.lean#L242) | [`Cactus/Contour/Mark`](PlaneGraphs/Cactus/Contour/Mark.lean) |
| Cross-cuts: the segment across a bridge at its middle, and for two edges of a cycle an arc across both through the inside of the cycle; each meets the contour in its ends, lies inside it otherwise, meets the drawing in the middles of the edges, and is the perpendicular to each edge near its middle | [`SimpleGraph.PlaneDrawing.IsContourScale.crossCut_bridge`](PlaneGraphs/Cactus/Contour/Mid.lean#L327), [`SimpleGraph.PlaneDrawing.IsContourScale.crossCut_cycle`](PlaneGraphs/Cactus/Contour/CrossCut.lean#L381) | [`Cactus/Contour/Mid`](PlaneGraphs/Cactus/Contour/Mid.lean), [`Cactus/Contour/CrossCut`](PlaneGraphs/Cactus/Contour/CrossCut.lean) |

## Palomar

The headline theorems are packaged for the [Palomar registry](https://palomar-registry.org), to which they have
not been submitted. The entry is the directory [`palomar/CactusDrawings/`](palomar/CactusDrawings):

- `Challenge.lean` states the theorems, with `sorry` proofs and the definitions they need, importing only
  Mathlib;
- `Solution.lean` proves the same statements from the library;
- `comparator.json` configures Comparator, which checks that the Solution proves the Challenge;
- `formalization.yaml` is the metadata (sources, scope, related formalizations).

| Entry | Theorems | Files |
| --- | --- | --- |
| [`palomar/CactusDrawings`](palomar/CactusDrawings) | the characterization of cactus graphs, regular drawings inside a wedge, the outer darts of bridges and of edges of cycles, the outer face walk, a simple closed curve within `ε` of the drawing with the drawing and the insides of the cycles in its inside | [`Challenge.lean`](palomar/CactusDrawings/Challenge.lean), [`Solution.lean`](palomar/CactusDrawings/Solution.lean), [`comparator.json`](palomar/CactusDrawings/comparator.json), [`formalization.yaml`](palomar/CactusDrawings/formalization.yaml) |

The definitions in the Challenge are copies of definitions of the library, made by
[`scripts/sync_challenge_defs.py`](scripts/sync_challenge_defs.py). Comparator runs by
`lake env lake comparator --config=palomar/CactusDrawings/comparator.json`, and the workflow
[`palomar_preflight_cactus_drawings.yml`](.github/workflows/palomar_preflight_cactus_drawings.yml) runs Palomar's verification on demand, once the repository is public.

## Method

The module docstrings describe each argument.

- **Drawings inside a wedge.** Strong induction on the number of vertices of a set `s` connected by
  its inside edges, for two statements at once: `s` can be drawn with a vertex at the apex of any
  open cone of angle less than `π`, everything else inside the cone and near the apex; and along a
  path of bridges of `s`, `s` can be drawn with the path on any segment and everything else to its
  left and near it. The graph is split at a bridge, at the two edges of a cycle at the root, or at
  the first edge of the path, and the parts are drawn in regions described by linear inequalities
  in the coordinates of a frame; a cycle through the root is drawn as a triangle with nothing
  inside it. The construction uses neither the Jordan curve theorem nor any result on plane graphs.
  Cactus graphs are outerplanar, and their plane drawings are folklore; this construction is the
  library's own proof.
- **The outer face walk.** Near a vertex the drawing is a union of radii, and the neighbours are
  ordered by the counterclockwise angle of their directions. Regularity makes the two edges of a
  cycle at a vertex consecutive, with the gap between them inside the cycle, so the face permutation
  preserves inner darts. Going counterclockwise around a vertex, the orbit of an outer dart passes
  through every outer dart into that vertex; it passes on to each neighbour along the edge when its
  dart is outer, and otherwise around the cycle of the edge: deleting the two edges of a cycle at a
  vertex of a cactus separates the vertex from its neighbours on the cycle, and an orbit that enters
  a set of vertices leaves it. Since the graph is connected, one orbit holds every outer dart.
- **The contour.** For `ε` small compared with separation constants of the drawing, the pieces of the
  contour form a cyclic chain of arcs meeting only in consecutive ends, hence a simple closed curve.
  The extreme vertex in the lexicographic order of the coordinates has a gap of more than a half turn
  outside every cycle; the points just beyond the arc there are joined to infinity off the contour,
  so those just before it, and then the whole connected drawing, lie inside the contour.
- **Plane topology.** The Jordan curve theorem ([`exists_compl_range_circle_eq_union`](https://github.com/vltanh/lean4-continuum-theory/blob/c3016646a5a7141e73d5a685b98130f06a20fd33/ContinuumTheory/Plane/JordanCurve.lean#L91)), the theorem
  on theta curves in a Janiszewski space ([`Janiszewski.IsCut.exists_isSplit`](https://github.com/vltanh/lean4-continuum-theory/blob/c3016646a5a7141e73d5a685b98130f06a20fd33/ContinuumTheory/Plane/Sphere/CrossCut.lean#L145)), applied in the
  sphere [`isJaniszewskiSpace_onePoint_complex`](https://github.com/vltanh/lean4-continuum-theory/blob/c3016646a5a7141e73d5a685b98130f06a20fd33/ContinuumTheory/Plane/JaniszewskiSpace.lean#L74), and the arc inside a path
  ([`Path.exists_isArc_subset_range`](https://github.com/vltanh/lean4-continuum-theory/blob/c3016646a5a7141e73d5a685b98130f06a20fd33/ContinuumTheory/Arc/OfPath.lean#L137)) are theorems of ContinuumTheory, linked at commit `c301664`.

No proof of the library rests on a result that is not proved in Lean.

### Sources

| Source | Reference | Used for |
| --- | --- | --- |
| K. Kuratowski, *Sur le problème des courbes gauches en topologie*, Fund. Math. 15 (1930), 271–283 | [doi:10.4064/fm-15-1-271-283](https://doi.org/10.4064/fm-15-1-271-283) | subdivisions of `K₅` and `K₃,₃` |
| F. Harary, G. E. Uhlenbeck, *On the number of Husimi trees, I*, Proc. Natl. Acad. Sci. USA 39 (1953), 315–322 | [doi:10.1073/pnas.39.4.315](https://doi.org/10.1073/pnas.39.4.315) | cactus graphs, under the name of Husimi trees |
| J. Edmonds, *A combinatorial representation for polyhedral surfaces*, Notices Amer. Math. Soc. 7 (1960), 646 (abstract) | no stable link found | faces as orbits of the face permutation of a rotation system |
| E. A. Dinitz, A. V. Karzanov, M. V. Lomonosov, *On the structure of the system of minimum edge cuts of a graph*, in *Studies in Discrete Optimization* (A. A. Fridman, ed.), Nauka, Moscow, 1976, 290–306 (in Russian) | [the Russian original](https://alexander-karzanov.net/ScannedOld/76_syst-min-cuts_001.pdf), a scan, for Section 7; [English translation](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf) of Sections 1–5 by A. V. Karzanov | the regularization of a plane drawing, regular drawings, and the contour of a regular drawing of a cactus (Section 7) |
| B. Mohar, C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001 | [Zbl 0979.05002](https://zbmath.org/?q=an:0979.05002) | rotation systems and face traversal |
| J. Harrison, HOL Light, `Multivariate/paths.ml` | [`inside`, `outside`](https://github.com/jrh13/hol-light/blob/a2a2741e6cb8cb6e1c1cc1170e877b31132d3f89/Multivariate/paths.ml#L15173) | the definitions of the inside and the outside of a set |

These works give notions; none of their proofs is followed.

## Literature

| Topic | Works |
| --- | --- |
| Planar graphs | Kuratowski (1930) characterized planar graphs by subdivisions of `K₅` and `K₃,₃`, and K. Wagner, *Über eine Eigenschaft der ebenen Komplexe*, Math. Ann. 114 (1937), 570–590 ([doi:10.1007/BF01594196](https://doi.org/10.1007/BF01594196)), by minors. That every planar graph has a straight-line drawing is due to K. Wagner, *Bemerkungen zum Vierfarbenproblem*, Jahresber. DMV 46 (1936), 26–32 ([Zbl 0014.18102](https://zbmath.org/?q=an:0014.18102)), I. Fáry, *On straight line representation of planar graphs*, Acta Sci. Math. (Szeged) 11 (1948), 229–233 (MR0026311), and S. K. Stein, *Convex maps*, Proc. Amer. Math. Soc. 2 (1951), 464–466 ([doi:10.1090/S0002-9939-1951-0041425-5](https://doi.org/10.1090/S0002-9939-1951-0041425-5)); W. T. Tutte, *How to draw a graph*, Proc. London Math. Soc. (3) 13 (1963), 743–767 ([doi:10.1112/plms/s3-13.1.743](https://doi.org/10.1112/plms/s3-13.1.743)), draws 3-connected planar graphs with convex faces. |
| Cactus graphs | K. Husimi, *Note on Mayers' theory of cluster integrals*, J. Chem. Phys. 18 (1950), 682–684 ([doi:10.1063/1.1747725](https://doi.org/10.1063/1.1747725)); Harary and Uhlenbeck (1953) |
| Face tracing | L. Heffter, *Ueber das Problem der Nachbargebiete*, Math. Ann. 38 (1891), 477–508 ([doi:10.1007/BF01203357](https://doi.org/10.1007/BF01203357)); Edmonds (1960); Mohar and Thomassen (2001) |
| The Jordan curve theorem and theta curves | O. Veblen, *Theory on plane curves in non-metrical analysis situs*, Trans. Amer. Math. Soc. 6 (1905), 83–98 ([doi:10.1090/S0002-9947-1905-1500697-4](https://doi.org/10.1090/S0002-9947-1905-1500697-4)); C. Thomassen, *The Jordan–Schönflies theorem and the classification of surfaces*, Amer. Math. Monthly 99 (1992), 116–130 ([doi:10.2307/2324180](https://doi.org/10.2307/2324180)), proves the Jordan curve theorem by way of the non-planarity of `K₃,₃`, and the Jordan–Schönflies theorem; T. C. Hales, *The Jordan curve theorem, formally and informally*, Amer. Math. Monthly 114 (2007), 882–894 ([doi:10.1080/00029890.2007.11920481](https://doi.org/10.1080/00029890.2007.11920481)) |
| Offset curves | R. T. Farouki, C. A. Neff, *Analytic properties of plane offset curves*, Comput. Aided Geom. Design 7 (1990), 83–99 ([doi:10.1016/0167-8396(90)90023-K](https://doi.org/10.1016/0167-8396(90)90023-K)) |

### Related formalizations

Searched on 2026-12-23: GitHub repository and code search, the Mathlib source, the Palomar registry,
and the Archive of Formal Proofs. Third-party code was read as text; none of it was built, and none
of it is used here. The projects are in Lean 4 unless said otherwise.

| Project | Overlap | Not seen there |
| --- | --- | --- |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) (at `6dd67a89`) | straight-line planar drawings in `ℂ` and their counterclockwise rotation scheme (`PaperLib/Combinatorics/PlanarIncidence/StraightLineRotation`); cactus graphs (`PaperLib/Combinatorics/CactusGraph`); outerplanarity of finite cacti, by excluded minors (`PaperLib/Combinatorics/SimpleGraph/Outerplanar/Blocks`) | regular drawings, outer face walks, contours |
| [formal-phylogenetics/lean4-nanuq](https://github.com/formal-phylogenetics/lean4-nanuq) (at `77547226`) | polygonal plane drawings in `ℂ`, faces, the outer face, Euler's formula (`Nanuq/Basic/Planar`) | cactus graphs |
| [kim-em/five-minus-epsilon](https://github.com/kim-em/five-minus-epsilon) (PALOMAR-2026-12-23-000092) | planarity as a drawing by simple arcs in the real plane (`lean/FiveMinus/Drawing.lean`) | straight-line drawings |
| [jtraverso/kuratowski](https://github.com/jtraverso/kuratowski) (PALOMAR-2026-10-15-000018), [Maokami/kuratowski-lean](https://github.com/Maokami/kuratowski-lean) (at `1c550f9c`), [jtraverso/planar-list-colouring](https://github.com/jtraverso/planar-list-colouring) (at `5b262124`) | Kuratowski's theorem, and Wagner's, for planarity defined by rotation systems of genus zero | drawings in the plane; each README says that the equivalence with topological embeddings is not formalized |
| [ZihuiBai/planar-graph-theory-lean](https://github.com/ZihuiBai/planar-graph-theory-lean) (at `c5d326ec`) | the five colour theorem, Kuratowski's theorem, Whitney's uniqueness theorem; a topological embedding in the sphere gives a rotation system, according to its README | straight-line drawings, cactus graphs |
| [RBarish-UTokyo/FourColorTheorem-Lean4](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4) (at `20fa3459`), [math-comp/fourcolor](https://github.com/math-comp/fourcolor) (Rocq) | G. Gonthier's proof of the four colour theorem, with planar maps as hypermaps and maps of the real plane | straight-line drawings |
| [Isabelle, AFP, Planarity Certificates](https://www.isa-afp.org/entries/Planarity_Certificates.html) | planarity by combinatorial maps, and that Kuratowski's theorem implies it, by L. Noschinski (2015) | drawings in the plane |
| C. Doczkal, *A variant of Wagner's theorem based on combinatorial hypermaps*, ITP 2021, LIPIcs 193, 17:1–17:17 ([doi:10.4230/LIPIcs.ITP.2021.17](https://doi.org/10.4230/LIPIcs.ITP.2021.17)) (Rocq) | Wagner's theorem for planarity by hypermaps (not read beyond its title) | |
| M. Yamamoto, S. Nishizaki, M. Hagiya, Y. Toda, *Formalization of planar graphs*, Higher Order Logic Theorem Proving and Its Applications (1995), LNCS, 369–384 ([doi:10.1007/3-540-60275-5_77](https://doi.org/10.1007/3-540-60275-5_77)) (HOL); G. Bauer, T. Nipkow, *The 5 colour theorem in Isabelle/Isar*, Theorem Proving in Higher Order Logics (2002), LNCS, 67–82 ([doi:10.1007/3-540-45685-6_6](https://doi.org/10.1007/3-540-45685-6_6)) | planar graphs (not read beyond their titles) | |
| [vltanh/lean4-continuum-theory](https://github.com/vltanh/lean4-continuum-theory), [rkirov/jordan_pick](https://github.com/rkirov/jordan_pick) (PALOMAR-2026-08-19-000001), [alok/JordanCurveTheorem](https://github.com/alok/JordanCurveTheorem), [TuriMath/jordan-curve-theorem](https://github.com/TuriMath/jordan-curve-theorem), [epfl-lara/jordan-curve-theorem](https://github.com/epfl-lara/jordan-curve-theorem), [alonamaloh/schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean), [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) | the Jordan curve theorem; this library uses that of ContinuumTheory | |
| [HOL Light](https://github.com/jrh13/hol-light) (at `a2a2741e`) | the Jordan curve theorem (`JORDAN_CURVE_THEOREM`) and the inside and the outside of a set, in `Multivariate/paths.ml`; Hales's proof in the directory `Jordan` | |
| [Mizar, article JORDAN](https://mizar.uwb.edu.pl/version/current/html/jordan.html) | the Jordan curve theorem, by A. Korniłowicz (2005) | |
| Mathlib | simple graphs, walks, cycles, bridges, `Circle`, `Complex.arg` | planar graphs, drawings, cactus graphs, the Jordan curve theorem |

No other formalization was found of regular drawings of cactus graphs, of their outer face walks, or of
offset contours of plane drawings.

## Shorter proofs

| Result | Sketch | Scope | Checked |
| --- | --- | --- | --- |
| A regular drawing of a finite cactus inside a wedge | Place the vertices on a short arc of a circle through `p`, in the order in which a walk around the outer face of a plane embedding first meets them, the root at `p`. Two chords of a circle cross only if their ends interleave, which this order excludes; a vertex on the circle is never inside an inscribed polygon, and an edge inside a cycle would be a chord of the cycle, which would put the edge on a second cycle with an edge of the first. | finite cactus graphs; it needs an order of the vertices in which no two edges interleave, which an induction on the cycles and bridges gives | on paper only |

## Using the library

Add to the [`lakefile.toml`](lakefile.toml) of your project:

```toml
[[require]]
name = "PlaneGraphs"
git = "https://github.com/vltanh/lean4-plane-graphs"  # [to be settled: the repository is not created yet]
rev = "<commit>"  # [to be settled: the full hash of a published commit]
```

The library requires Mathlib and ContinuumTheory. Its [`lakefile.toml`](lakefile.toml) requires ContinuumTheory by the
path `../lean4-continuum-theory`; [to be settled: the commit of ContinuumTheory that it will require by git].
The Lean and Mathlib versions are those of [`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml). The library uses
Lean's module system: import a single module, such as

```lean
import PlaneGraphs.Cactus.Wedge
```

or everything by `import PlaneGraphs`.

| Directory | Content |
| --- | --- |
| [`PlaneGraphs/Drawing`](PlaneGraphs/Drawing) | straight-line drawings, polygons of cycles, the drawing near a vertex, rotations, gluing and redrawing |
| [`PlaneGraphs/Topology`](PlaneGraphs/Topology) | the inside and the outside of a set, sectors, cones and rays, cross-cuts and theta curves |
| [`PlaneGraphs/Cactus`](PlaneGraphs/Cactus) | cactus graphs, their splits, drawings inside a wedge, the outer face walk |
| [`PlaneGraphs/Cactus/Contour`](PlaneGraphs/Cactus/Contour) | the contour at distance `ε` and its properties |
| [`PlaneGraphs/Subdivision.lean`](PlaneGraphs/Subdivision.lean) | subdivisions of graphs |
| [`palomar`](palomar) | the Palomar entry |
| [`scripts`](scripts) | the axiom audit, the links of the documents, the tables, the copies of the definitions in the Challenge |

To build and check the repository:

```bash
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
python3 scripts/linkify_docs.py --check
python3 scripts/check_md_tables.py README.md
```

## Credits

Maintained by The-Anh Vu-Le. The statements, the proofs and the documents were written with Claude Code, by the models
Claude Opus 5.6 and Claude Opus 5.5 (Anthropic). Lean has checked the proofs; no person has reviewed them or the
statements. The mathematics of the notions is that of the authors named above.

## Licence

Apache License 2.0; see [LICENSE](LICENSE).
