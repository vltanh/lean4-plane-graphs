module

public meta import Lean.Elab.Command
-- One `import all` line per module of the library and per Solution of `palomar/`, so that the
-- proofs are visible (the module system hides them from a plain `import`). Generate the lines with
--   { find PlaneGraphs -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
-- No Challenge is imported: each holds a copy of definitions of the library.
import all PlaneGraphs.Cactus.Blocks
import all PlaneGraphs.Cactus.Contour.Corner
import all PlaneGraphs.Cactus.Contour.CrossCut
import all PlaneGraphs.Cactus.Contour.Defs
import all PlaneGraphs.Cactus.Contour.Inside
import all PlaneGraphs.Cactus.Contour.Main
import all PlaneGraphs.Cactus.Contour.Mark
import all PlaneGraphs.Cactus.Contour.Mid
import all PlaneGraphs.Cactus.Contour.Pieces
import all PlaneGraphs.Cactus.Contour.Scale
import all PlaneGraphs.Cactus.Contour.Simple
import all PlaneGraphs.Cactus.Defs
import all PlaneGraphs.Cactus.Gluing
import all PlaneGraphs.Cactus.Induce
import all PlaneGraphs.Cactus.Tour
import all PlaneGraphs.Cactus.Wedge
import all PlaneGraphs.Cactus.WedgeSector
import all PlaneGraphs.Drawing.Basic
import all PlaneGraphs.Drawing.Cycle
import all PlaneGraphs.Drawing.Defs
import all PlaneGraphs.Drawing.Local
import all PlaneGraphs.Drawing.OnSet
import all PlaneGraphs.Drawing.Replace
import all PlaneGraphs.Drawing.Rotation
import all PlaneGraphs.Drawing.Straight
import all PlaneGraphs.Subdivision
import all PlaneGraphs.Topology.Cone
import all PlaneGraphs.Topology.CrossCut
import all PlaneGraphs.Topology.Inside
import all PlaneGraphs.Topology.Sector
import all PlaneGraphs.Topology.SectorComplement
import all CactusDrawings.Solution

/-!
# Axiom audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

Checks every declaration of the library and of the Solutions in `palomar/`, including private and
auxiliary ones: the run fails if one depends on an axiom other than Lean's standard `propext`,
`Classical.choice` and `Quot.sound`. A `sorry` shows up as the axiom `sorryAx`, and fails the run
too (`allowSorry := false`); with `allowSorry := true`, for work in progress, the declarations that
depend on `sorryAx` are listed instead. (The Challenges in `palomar/`, whose theorems are stated
with `sorry`, are not imported.) Prints the axioms on which the main theorems and the theorems of
the Solutions depend.
-/

open Lean Elab Command

namespace Audit

/-- Whether declarations may still depend on `sorryAx`. -/
meta def allowSorry : Bool := false

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The main theorems of the library, and the theorems of the Challenges in `palomar/`, as proved in
the Solutions. -/
meta def mainResults : List Name :=
  [``SimpleGraph.IsCactus.exists_isRegular_image_subset_openWedge,
   ``SimpleGraph.IsCactus.exists_isRegular,
   ``SimpleGraph.PlaneDrawing.IsRegular.nonempty_outerTour,
   ``SimpleGraph.PlaneDrawing.IsRegular.sameCycle_of_isOuterDart,
   ``SimpleGraph.PlaneDrawing.IsRegular.exists_contourProperties,
   ``SimpleGraph.PlaneDrawing.isSimpleClosedCurve_polygon,
   ``Set.exists_split_inside_of_isSimpleClosedCurve,
   ``SimpleGraph.isCactus_iff_subsingleton_inter,
   ``SimpleGraph.IsCactus.isEmpty_subdivision_complete,
   ``SimpleGraph.IsCactus.isEmpty_subdivision_bipartite,
   ``CactusDrawingsChallenge.isCactus_iff_subsingleton_inter,
   ``CactusDrawingsChallenge.exists_isRegular_image_subset_wedge,
   ``CactusDrawingsChallenge.isOuterDart_of_isBridge,
   ``CactusDrawingsChallenge.isOuterDart_iff_not_isOuterDart,
   ``CactusDrawingsChallenge.nonempty_outerTour,
   ``CactusDrawingsChallenge.exists_contour]

/-- Whether `m` is a module of the library or a Solution of `palomar/`. -/
meta def isLibraryModule (m : Name) : Bool :=
  [`PlaneGraphs, `CactusDrawings.Solution].any (·.isPrefixOf m)

/-- The constants declared in the library and in the Solutions. -/
meta def libraryConstants (env : Environment) : Array Name := Id.run do
  let mut s : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.push c
  return s

elab "#audit" : command => do
  let env ← getEnv
  let mut rows : Array String := #[]
  for n in mainResults do
    let axs ← liftCoreM <| collectAxioms n
    rows := rows.push s!"{n}: {axs.toList}"
  logInfo ("\n".intercalate rows.toList)
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  let mut sorries : Array Name := #[]
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    let other := axs.filter (!standardAxioms.contains ·)
    if other.isEmpty then continue
    if other.all (· == ``sorryAx) then
      unless c.isInternal do sorries := sorries.push c
    else
      bad := bad.push c
  let sorted := sorries.qsort (·.toString < ·.toString)
  logInfo (s!"Checked {library.size} declarations of the library and the Solutions.\n" ++
    s!"{sorted.size} public declarations depend on `sorryAx`:\n" ++
    "\n".intercalate (sorted.toList.map toString))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"
  if !allowSorry && !sorries.isEmpty then
    throwError m!"declarations depend on `sorryAx`: {sorted}"

end Audit

#audit
