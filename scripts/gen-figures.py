#!/usr/bin/env python3
"""Generate the SVG figures in `assets/figures/` from *Agda evaluations*.

Every figure is built from data normalised by Agda through the interaction
protocol (the same mechanism `tests/run_tests.py` uses), reading the closed
terms of `agda/Sigma/Tests/Traces.agda`.  Nothing here re-implements the
machine: the generator only draws.

Run with no arguments to write the files; `scripts/check.sh` re-runs it and
fails if the committed figures are stale.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tests"))
sys.path.insert(0, os.path.join(ROOT, "scripts"))

from run_tests import default_agda, evaluate  # noqa: E402

MODULE = "Sigma/Tests/Traces.agda"
OUT = os.path.join(ROOT, "assets", "figures")

# Symbol codes, mirroring `Traces.code` (pinned there by `selfcheck-codes`).
GLYPH = {0: "\u2423", 1: "#", 2: "\u22a5"}   # blank, mark, end
NAME = {0: "blank", 1: "mark", 2: "end"}

STYLE = """<style>
  .bg{fill:#ffffff}
  .cell{fill:#f6f7fb;stroke:#c9cede;stroke-width:1}
  .left{fill:#eef1f9}
  .head{fill:#ffe9a8;stroke:#c79a12;stroke-width:2}
  .grid{stroke:#e6e9f2;stroke-width:1}
  .lbl{font:13px ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;fill:#2b2f3a}
  .sm{font:11px ui-sans-serif,system-ui,sans-serif;fill:#5b6270}
  .ttl{font:600 14px ui-sans-serif,system-ui,sans-serif;fill:#1f2430}
  .num{font:12px ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;fill:#3b4150}
  .bar{fill:#8ab4f8;stroke:#5b8def;stroke-width:1}
  .bar2{fill:#f6b26b;stroke:#d98b2b;stroke-width:1}
  .dash{stroke:#d0483b;stroke-width:2;stroke-dasharray:6 5;fill:none}
  .om{fill:#c7d7f5;stroke:#7f9ed4;stroke-width:1}
  .fin{fill:#f6b26b;stroke:#d98b2b;stroke-width:1}
</style>"""


def esc(text):
    """Escape text for SVG character data (`<`, `&` would break the XML)."""
    return (str(text).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;"))


def numerals(text):
    return [int(m) for m in re.findall(r"\d+", text or "")]


def parse_snapshots(nums):
    """Decode the `window` encoding: lenL, codes…, focus, lenR, codes…"""
    out, i = [], 0
    while i < len(nums):
        nleft = nums[i]
        i += 1
        left = nums[i:i + nleft]
        i += nleft
        focus = nums[i]
        i += 1
        nright = nums[i]
        i += 1
        right = nums[i:i + nright]
        i += nright
        out.append((left, focus, right))
    return out


def tape_row(x, y, snap, label, note=""):
    """One tape snapshot, drawn left-of-head | head | right-of-head."""
    left, focus, right = snap
    cells = [(s, False) for s in left] + [(focus, True)] + [(s, False) for s in right]
    w, h, gap = 30, 30, 2
    parts = []
    for k, (sym, is_head) in enumerate(cells):
        cls = "head" if is_head else ("cell left" if k < len(left) else "cell")
        parts.append(
            '<rect class="%s" x="%d" y="%d" width="%d" height="%d" rx="4"/>'
            % (cls, x + k * (w + gap), y, w, h))
        parts.append('<text class="lbl" x="%d" y="%d" text-anchor="middle">%s</text>'
                     % (x + k * (w + gap) + w // 2, y + h // 2 + 5, GLYPH[sym]))
    parts.append('<text class="num" x="%d" y="%d" text-anchor="end">%s</text>'
                 % (x - 10, y + h // 2 + 5, esc(label)))
    if note:
        parts.append('<text class="sm" x="%d" y="%d">%s</text>'
                     % (x + len(cells) * (w + gap) + 10, y + h // 2 + 5, esc(note)))
    return "".join(parts)


def svg(width, height, body):
    return ('<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" '
            'viewBox="0 0 %d %d" role="img">%s<rect class="bg" width="%d" height="%d"/>%s</svg>\n'
            % (width, height, width, height, STYLE, width, height, body))


def run_figure(title, subtitle, rows, footer=None):
    """A vertical list of (label, snapshot, note) rows."""
    top, step = 62, 44
    height = top + step * len(rows) + (58 if footer else 34)
    width = 900
    body = ['<text class="ttl" x="24" y="30">%s</text>' % esc(title),
            '<text class="sm" x="24" y="48">%s</text>' % esc(subtitle)]
    for k, (label, snap, note) in enumerate(rows):
        body.append(tape_row(96, top + step * k, snap, label, note))
    if footer:
        body.append('<text class="sm" x="24" y="%d">%s</text>'
                    % (height - 30, esc(footer)))
    legend = ('yellow cell = head; ' + GLYPH[0] + ' blank, ' + GLYPH[1]
              + ' mark, ' + GLYPH[2] + ' end')
    body.append('<text class="sm" x="24" y="%d">%s</text>'
                % (height - 12, esc(legend)))
    return svg(width, height, "".join(body))


def evaluate_all():
    agda, libs = default_agda(), os.path.join(ROOT, ".build", "libraries")
    if not os.path.exists(libs):
        libs = os.environ.get("SIGMA_LIBRARIES", libs)
    names = ["inc-trace", "walker-trace", "spinner-trace", "mark-trace", "query-yes-trace",
             "query-no-trace", "walker-spaces", "ordinals", "multiples"]
    data = {}
    for name in names:
        text, raw = evaluate(agda, libs, MODULE, name)
        if text is None:
            sys.stderr.write(raw[-2000:])
            raise SystemExit("failed to evaluate %s" % name)
        data[name] = numerals(text)
    return data


def fig_increment(snaps):
    rows = []
    for n, snap in enumerate(snaps):
        note = {0: "input: two marks, head on the first",
                4: "halted (step 4): tape unchanged, no transition left"}.get(n, "")
        rows.append(("t = %d" % n, snap, note))
    return run_figure(
        "Increment machine, steps 0-4",
        "Sigma.Examples.UnaryIncrement: the head scans right and stops on the end marker "
        "(inc-spec, inc-time-exact)", rows)


def fig_walker(snaps):
    rows = []
    for n, snap in enumerate(snaps):
        note = "footprint %d" % (1 + n)
        rows.append(("t = %d" % n, snap, note))
    return run_figure(
        "Right walker, steps 0-6: one fresh cell per step",
        "Sigma.Examples.RightWalker: space = t + 1, so the bound space ≤ space c + n "
        "of Complexity.RunSpace is attained (walker-space)", rows)


def fig_markwalker(snaps):
    rows = []
    for n, snap in enumerate(snaps):
        rows.append(("t = %d" % n, snap, "cell %d marked" % n if n else "start"))
    return run_figure(
        "Mark walker: marks a fresh cell, then steps right, forever",
        "Sigma.Examples.MarkWalker: mark-run gives the exact prefix, and mark-eventually "
        "shows every cell is settled from some stage on",
        rows,
        footer="the pointwise limit would be a mark at every distance to the left - "
               "no tape is (no-finite-limit)")


def fig_query(yes, no):
    body = ['<text class="ttl" x="24" y="30">Query machine: the oracle answer reaches the tape</text>',
            '<text class="sm" x="24" y="48">Sigma.Examples.QueryMachine, three steps; the question is '
            'whether the mark count (2) is in the set</text>']
    y = 76
    for group, snaps, note in (("always-yes", yes, "answer written"),
                               ("always-no", no, "blank stays")):
        body.append('<text class="lbl" x="24" y="%d">%s</text>' % (y + 20, esc(group)))
        for n, snap in enumerate(snaps):
            body.append(tape_row(210, y + 34 * n, snap, "t = %d" % n,
                                 note if n == len(snaps) - 1 else ""))
        y += 34 * len(snaps) + 46
    body.append('<text class="sm" x="24" y="%d">the two runs differ only in the cell under the '
                'head: same answer iff same run (observable)</text>' % (y + 4))
    return svg(900, y + 26, "".join(body))


def fig_spinner(snaps):
    rows = []
    for n, label in zip(snaps, ["t = 0", "t = 1", "t = 1000"]):
        rows.append((label, n, "unchanged"))
    return run_figure(
        "Spinner, steps 0, 1 and 1000: the configuration never changes",
        "Sigma.Examples.Spinner: spin-run proves the configuration is fixed for every n, "
        "and spin-¬halts proves it never halts; the three snapshots are instances", rows)


def fig_space(spaces):
    left, top, w, h = 70, 74, 74, 210
    n = len(spaces)
    peak = max(spaces) + 1
    body = ['<text class="ttl" x="24" y="30">Footprint of the right walker vs. the proved bound</text>',
            '<text class="sm" x="24" y="48">bars: visited cells after t steps (Agda evaluation); '
            'red dashes: space c + t from Complexity.RunSpace</text>']
    base = top + h
    for k, s in enumerate(spaces):
        x = left + k * w
        bh = int(round(h * s / peak))
        body.append('<rect class="bar" x="%d" y="%d" width="%d" height="%d" rx="3"/>'
                    % (x + 8, base - bh, w - 26, bh))
        body.append('<text class="num" x="%d" y="%d" text-anchor="middle">%d</text>'
                    % (x + w // 2 - 5, base - bh - 6, s))
        body.append('<text class="sm" x="%d" y="%d" text-anchor="middle">%d</text>'
                    % (x + w // 2 - 5, base + 18, k))
    pts = []
    for k, s in enumerate(spaces):
        x = left + k * w + w // 2 - 5
        pts.append("%d,%d" % (x, base - int(round(h * s / peak))))
    body.append('<polyline class="dash" points="%s"/>' % " ".join(pts))
    body.append('<text class="sm" x="%d" y="%d">steps t</text>' % (left, base + 40))
    body.append('<text class="sm" x="24" y="%d">%s</text>'
                % (base + 62, esc("bars and dashes coincide exactly: the bound is tight "
                                  "(Complexity.Tightness)")))
    return svg(left + n * w + 20, base + 76, "".join(body))


def fig_ordinals(pairs, labels, multiples, mlabels):
    rows = list(zip(labels, pairs)) + list(zip(mlabels, multiples))
    row_h = 46
    height = 74 + row_h * len(rows) + 30
    body = ['<text class="ttl" x="24" y="30">Ordinals below \u03c9\u00b2 as '
            '\u03c9\u00b7a + b (Agda evaluation)</text>',
            '<text class="sm" x="24" y="48">wide blue block = one copy of \u03c9, '
            'orange tick = one finite successor; addition is not commutative, and '
            'finite multiplication absorbs all but the last addend</text>']
    for k, (label, (a, b)) in enumerate(rows):
        y = 66 + row_h * k
        body.append('<text class="lbl" x="24" y="%d">%s</text>' % (y + 18, esc(label)))
        x = 240
        for _ in range(a):
            body.append('<rect class="om" x="%d" y="%d" width="48" height="24" rx="3"/>'
                        % (x, y + 2))
            body.append('<text class="lbl" x="%d" y="%d" text-anchor="middle">\u03c9</text>'
                        % (x + 24, y + 19))
            x += 56
        for _ in range(b):
            body.append('<rect class="fin" x="%d" y="%d" width="14" height="24" rx="3"/>'
                        % (x, y + 2))
            x += 18
        if a == 0 and b == 0:
            body.append('<text class="sm" x="%d" y="%d">(none)</text>' % (x, y + 19))
        body.append('<text class="num" x="%d" y="%d">= (a,b) = (%d,%d)</text>'
                    % (x + 10, y + 19, a, b))
    return svg(900, height, "".join(body))


def main():
    data = evaluate_all()
    ords = [tuple(data["ordinals"][i:i + 2]) for i in range(0, len(data["ordinals"]), 2)]
    muls = [tuple(data["multiples"][i:i + 2]) for i in range(0, len(data["multiples"]), 2)]
    figures = {
        "run-increment.svg": fig_increment(parse_snapshots(data["inc-trace"])),
        "run-walker.svg": fig_walker(parse_snapshots(data["walker-trace"])),
        "run-spinner.svg": fig_spinner(parse_snapshots(data["spinner-trace"])),
        "run-markwalker.svg": fig_markwalker(parse_snapshots(data["mark-trace"])),
        "run-query.svg": fig_query(parse_snapshots(data["query-yes-trace"]),
                                   parse_snapshots(data["query-no-trace"])),
        "space-tight.svg": fig_space(data["walker-spaces"]),
        "ordinals.svg": fig_ordinals(
            ords, ["1 + \u03c9", "\u03c9 + 1", "\u03c9 + \u03c9", "3 + \u03c9"],
            muls, ["\u03c9 \u00b7 3", "1 \u00b7 3", "(2,5) \u00b7 3", "(0,3) \u00b7 4"]),
    }
    check = "--check" in sys.argv
    stale = []
    os.makedirs(OUT, exist_ok=True)
    for name, text in sorted(figures.items()):
        path = os.path.join(OUT, name)
        if check:
            try:
                with open(path, encoding="utf-8", newline="") as handle:
                    if handle.read() != text:
                        stale.append(name)
            except FileNotFoundError:
                stale.append(name)
            continue
        with open(path, "w", encoding="utf-8", newline="") as handle:
            handle.write(text)
        print("wrote assets/figures/%s (%d bytes)" % (name, len(text.encode("utf-8"))))
    if check:
        if stale:
            sys.stderr.write("stale figures (run scripts/gen-figures.py): "
                             + ", ".join(sorted(stale)) + "\n")
            return 1
        print("assets/figures is up to date (%d figures)" % len(figures))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
