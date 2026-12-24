#!/usr/bin/env python3
"""Copy the definitions of the library that the Challenges need into them, or check the copies.

Comparator requires every constant that a Challenge statement uses to be the same in the Challenge
and in the Solution's environment. A Challenge may not import the library, so it contains copies of
the definitions of the library that its statements use, between the two lines

    -- BEGIN SHARED DEFINITIONS
    -- END SHARED DEFINITIONS

This script writes that block. For each module listed below it takes the declarations named there,
each from its docstring to the next blank line, and puts them in a section with the scopes in which
they stand in the module: the `namespace` and `section` blocks around them and the `open`,
`universe` and `variable` commands in force there, so that they elaborate in the same way in both
places. Comparator makes the final check.

Run from anywhere in the repository:

    python3 scripts/sync_challenge_defs.py           # rewrite the blocks in the Challenges
    python3 scripts/sync_challenge_defs.py --check   # exit 1 if a copy differs (for CI)
"""

import re
import sys
from pathlib import Path

# ---- configuration -------------------------------------------------------------------------
# The directory of the library's modules, and for each Challenge the modules, in the order of their
# imports, with the declarations to copy from each, in the order of the module.
SRC = 'PlaneGraphs'
CHALLENGES = {
    'palomar/CactusDrawings/Challenge.lean': [
        ('Topology/Sector', ['ccwAngle', 'diskSector']),
        ('Drawing/Straight', ['straightSeg', 'straightImageOn', 'straightPolygon']),
        ('Drawing/Defs', ['PlaneDrawing']),
        ('Drawing/Basic', ['seg', 'image', 'polygon']),
        ('Topology/Inside', ['inside', 'outside']),
        ('Drawing/Cycle', ['inside', 'outside', 'IsRegular']),
        ('Drawing/Local', ['dir', 'nextCCW', 'gap']),
        ('Cactus/Defs', ['IsCactus']),
        ('Cactus/Tour', ['IsInnerDart', 'IsOuterDart', 'OuterTour']),
    ],
}
BEGIN = '-- BEGIN SHARED DEFINITIONS\n'
END = '-- END SHARED DEFINITIONS\n'
# ---------------------------------------------------------------------------------------------

ROOT = Path(__file__).resolve().parent.parent
# The section of the module's body, which the Challenge's own section replaces.
START = re.compile(r'^@\[expose\] public (?:noncomputable )?section\n', re.M)
NAMESPACE = re.compile(r'namespace (\S+)\s*$')
SECTION = re.compile(r'(?:@\[[^\]]*\] )?(?:public )?(?:noncomputable )?section(?: (\S+))?\s*$')
END_SCOPE = re.compile(r'end(?: (\S+))?\s*$')
COMMAND = re.compile(r'(?:open|universe|variable) ')


class Scope:
    """A `namespace` or `section` block of the module, with the commands in force in it."""

    def __init__(self, opener: str, name: str | None):
        self.opener, self.name, self.commands = opener, name, []

    def open_line(self) -> str:
        return f'{self.opener} {self.name}' if self.name else self.opener

    def end_line(self) -> str:
        return f'end {self.name}' if self.name else 'end'


def scopes(text: str, body: int) -> list[tuple[int, list[Scope]]]:
    """For each line of the body, its offset and the scopes open there, the outermost first; the
    module's own section is the first. Each scope records its commands with their offsets."""
    root = Scope('section', None)
    stack, out = [root], []
    lines = text[body:].split('\n')
    offsets, o = [], body
    for line in lines:
        offsets.append(o)
        o += len(line) + 1
    i = 0
    while i < len(lines):
        line = lines[i]
        out.append((offsets[i], list(stack)))
        if m := NAMESPACE.match(line):
            stack.append(Scope('namespace', m.group(1)))
        elif m := SECTION.match(line):
            stack.append(Scope('section', m.group(1)))
        elif END_SCOPE.match(line) and len(stack) > 1:
            stack.pop()
        elif COMMAND.match(line) and not line.rstrip().endswith(' in'):
            start, command = offsets[i], [line]
            while i + 1 < len(lines) and lines[i + 1][:1] in (' ', '\t') and lines[i + 1].strip():
                i += 1
                command.append(lines[i])
            stack[-1].commands.append((start, '\n'.join(command)))
        i += 1
    return out


def declaration(text: str, module: str, name: str) -> tuple[int, str]:
    """The place and the source of a declaration, docstring included."""
    head = re.compile(r'^(?:@\[[^\n]*\]\s)?(?:protected )?(?:noncomputable )?'
                      r'(?:def|structure|class|abbrev) '
                      + re.escape(name) + r'(?=[\s:({\[])', re.M)
    found = list(head.finditer(text))
    if len(found) != 1:
        sys.exit(f'{module}: expected one declaration of {name}, found {len(found)}')
    start = found[0].start()
    doc = text.rfind('/-- ', 0, start)
    if doc < 0 or text.find('-/\n', doc) + len('-/\n') != start:
        sys.exit(f'{module}: {name} has no docstring just before it')
    end = text.find('\n\n', start)
    return doc, (text[doc:] if end < 0 else text[doc:end]).rstrip('\n') + '\n'


def section(module: str, names: list[str]) -> str:
    """The section of a Challenge with the declarations of one module, in their scopes."""
    path = ROOT / SRC / f'{module}.lean'
    text = path.read_text()
    m = START.search(text)
    if not m:
        sys.exit(f'{module}: no line "@[expose] public section"')
    decls = [declaration(text, module, n) for n in names]
    if [d[0] for d in decls] != sorted(d[0] for d in decls):
        sys.exit(f'{module}: the declarations are listed in another order than in the module')
    table = scopes(text, m.end())
    parts = [f'section -- {SRC}/{module}.lean\n']  # scope lines, and declarations as tuples
    emitted: list[Scope] = []  # the scopes opened in the copy, the module's section first
    done: dict[int, int] = {}  # for each scope, how many of its commands are copied

    def pending(scope: Scope, place: int) -> list[str]:
        """The commands of `scope` before `place` that are not copied yet."""
        return [c for o, c in scope.commands[done.get(id(scope), 0):] if o < place]

    for place, source in decls:
        stack = next(s for o, s in reversed(table) if o <= place)
        # The scopes shared with the copy, up to the first one that has commands still to copy
        # while a scope inside it is open in the copy.
        common = 1
        while (common < min(len(emitted), len(stack)) and emitted[common] is stack[common]
               and not pending(stack[common - 1], place)):
            common += 1
        for scope in reversed(emitted[common:]):
            parts.append(scope.end_line() + '\n')
        emitted = emitted[:common]
        for k, scope in enumerate(stack):
            if k >= len(emitted):
                if k > 0:  # the module's section is the copy's own section
                    parts.append(scope.open_line() + '\n')
                emitted.append(scope)
            new = pending(scope, place)
            parts.extend(c + '\n' for c in new)
            done[id(scope)] = done.get(id(scope), 0) + len(new)
        parts.append((source,))
    for scope in reversed(emitted[1:]):
        parts.append(scope.end_line() + '\n')
    parts.append('end\n')
    # A blank line around each declaration; the scope lines between them stay together.
    out = parts[0]
    for prev, part in zip(parts, parts[1:]):
        gap = '\n' if isinstance(prev, tuple) or isinstance(part, tuple) else ''
        out += gap + (part[0] if isinstance(part, tuple) else part)
    return out


def sync(name: str, modules: list[tuple[str, list[str]]], check: bool) -> bool:
    """Write (or, with `check`, compare) the block of one Challenge; return whether it was current."""
    path = ROOT / name
    text = path.read_text()
    if text.count(BEGIN) != 1 or text.count(END) != 1 or text.index(END) < text.index(BEGIN):
        sys.exit(f'{name}: expected exactly one pair of markers')
    i, j = text.index(BEGIN) + len(BEGIN), text.index(END)
    block = '\n' + '\n'.join(section(m, names) for m, names in modules) + '\n'
    current = text[i:j] == block
    if check:
        print(f'{name}: the definitions match the library' if current else
              f'{name}: the definitions differ from the library; run '
              'python3 scripts/sync_challenge_defs.py')
    else:
        path.write_text(text[:i] + block + text[j:])
        print(f'{name}: definitions copied')
    return current


def main() -> None:
    args = sys.argv[1:]
    if any(a != '--check' for a in args):
        print(__doc__.strip())
        sys.exit(0 if args[0] in ('-h', '--help') else 2)
    check = '--check' in args
    current = [sync(c, modules, check) for c, modules in CHALLENGES.items()]
    if check and not all(current):
        sys.exit(1)


if __name__ == '__main__':
    main()
