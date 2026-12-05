import Lean

/-!
# Wu Zetian — an axiom audit

The command `#axiom_audit <namespace> against "<file>"` walks every theorem
in a namespace, calls `Lean.collectAxioms` (the function `#print axioms`
calls), and checks the text against a committed file.

The columns are `propext`, `Classical.choice`, `Quot.sound`, and everything
else. "Everything else" is where a user-added `axiom` shows up, and also
where `sorryAx` or `Lean.ofReduceBool` would show up.

Declarations whose docstring contains the word "postulate" are listed
separately. In `god-freedom-immortality` the Kantian slots are definitions
of that shape, not `axiom` commands, so they do not appear in the theorem
footprint unless a proof uses them as axioms. The audit says so instead of
pretending they are kernel axioms.

Regenerate the committed files with `AXIOM_AUDIT_WRITE=1 lake build`.
Without that variable, a drift is an error.
-/

open Lean Elab Command

namespace HouseLeanBuilds.WuZetian

private def isMarked (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

private def mark (axs : Array Name) (n : Name) : String :=
  if axs.any (· == n) then "yes" else "no"

private def otherAxioms (axs : Array Name) : Array Name :=
  axs.filter fun n => !isMarked n

private def axiomMessage (n : Name) (axs : Array Name) : String :=
  if axs.isEmpty then
    s!"'{n}' does not depend on any axioms"
  else
    let body := String.intercalate ", " (axs.toList.map toString)
    s!"'{n}' depends on axioms: [{body}]"

private def row (n : Name) (axs : Array Name) : String :=
  let others := otherAxioms axs
  let otherStr :=
    if others.isEmpty then "none"
    else String.intercalate ", " (others.toList.map toString)
  axiomMessage n axs ++ "\n" ++
    s!"| `{n}` | {mark axs ``propext} | {mark axs ``Classical.choice} | {mark axs ``Quot.sound} | {otherStr} |"

private def mentionsPostulate (doc : String) : Bool :=
  (doc.toLower.splitOn "postulate").length > 1

private def auditText (ns : Name) : CommandElabM String := do
  let env ← getEnv
  let mut thms : Array Name := #[]
  let mut axsDeclared : Array Name := #[]
  let mut postulates : Array String := #[]
  for (n, info) in env.constants do
    if ns.isPrefixOf n && !n.isInternal && !n.isInternalDetail then
      match info with
      | .thmInfo _ =>
        thms := thms.push n
      | .axiomInfo _ =>
        axsDeclared := axsDeclared.push n
      | .defnInfo _ | .opaqueInfo _ =>
        if let some doc ← findDocString? env n then
          if mentionsPostulate doc then
            postulates := postulates.push s!"- `{n}` (definition whose docstring says postulate; not a kernel axiom)"
      | _ => pure ()
  thms := thms.qsort Name.lt
  axsDeclared := axsDeclared.qsort Name.lt
  postulates := postulates.qsort (· < ·)
  let mut lines : Array String := #[]
  lines := lines.push s!"# Axiom audit: {ns}"
  lines := lines.push "# Lean.collectAxioms, the function `#print axioms` calls."
  lines := lines.push "# Columns after each printout: propext | Classical.choice | Quot.sound | other."
  lines := lines.push ""
  lines := lines.push "## Axioms declared in this namespace"
  if axsDeclared.isEmpty then
    lines := lines.push "(none)"
  else
    for n in axsDeclared do
      lines := lines.push s!"- `{n}`"
  lines := lines.push ""
  lines := lines.push "## Declarations whose docstring contains \"postulate\""
  if postulates.isEmpty then
    lines := lines.push "(none)"
  else
    for line in postulates do
      lines := lines.push line
  lines := lines.push ""
  lines := lines.push "## Theorems"
  lines := lines.push ""
  lines := lines.push "| theorem | propext | Classical.choice | Quot.sound | other |"
  lines := lines.push "| --- | --- | --- | --- | --- |"
  for n in thms do
    let axs := (← collectAxioms n).qsort Name.lt
    lines := lines.push (row n axs)
    lines := lines.push ""
  return String.intercalate "\n" lines.toList ++ "\n"

elab "#axiom_audit " ns:ident " against " path:str : command => do
  let text ← auditText ns.getId
  let p := path.getString
  let write? ← IO.getEnv "AXIOM_AUDIT_WRITE"
  if write?.isSome then
    IO.FS.createDirAll (System.FilePath.parent p |>.getD ".")
    IO.FS.writeFile p text
    logInfo m!"Wrote {p} ({text.length} bytes)"
  else
    let existing ← IO.FS.readFile p
    if existing != text then
      throwError "Axiom audit for {ns.getId} does not match {p}.\nRegenerate with AXIOM_AUDIT_WRITE=1 lake build.\n---- produced ----\n{text}\n---- end ----"

end HouseLeanBuilds.WuZetian
