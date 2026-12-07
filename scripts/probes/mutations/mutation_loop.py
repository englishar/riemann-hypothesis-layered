"""Mutation probe: which proofs in `Strip` unfold the weight `lambdaKResidueClass`?

A probe, not part of the proof. It backs part of `ABC.md` (Where the arithmetic enters).

Apply a mutation (`chi.patch` or `lam.patch`) to a scratch copy of the repository, then run this
script on it. It loops: `lake build Strip`; for every error, replace the proof of the enclosing
top-level declaration by `sorry` and log it; repeat until the build succeeds. The log lists the
proofs that used the property the mutation removed (direct breakages in round 1, knock-on breakages
in later rounds); every proof not in the log was rebuilt unchanged.

Run only on a scratch copy: it edits the source files in place.

    python3 mutation_loop.py <tree> <logfile>
"""
import os
import re
import subprocess
import sys

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec )*"
                  r"(lemma|theorem|def|abbrev|instance)\b\s*([^\s:({\[]*)")
TOP = re.compile(r"^(?:/--|/-!|@\[|lemma|theorem|def|abbrev|instance|private|protected|noncomputable|"
                 r"end\b|namespace|section|variable|open|omit|include|attribute|set_option|#|example|"
                 r"structure|class|opaque|axiom)")
ERROR = re.compile(r"^error: (src/[^:]+\.lean):(\d+):\d+: (.*)$", re.M)


def sorry_out(path, items, rnd, log):
    """Replace the proofs of the declarations containing the error lines `items` by `sorry`."""
    lines = open(path).read().split("\n")
    done = set()
    for ln, msg in sorted(items, reverse=True):
        i = ln - 1
        while i >= 0 and not DECL.match(lines[i]):
            i -= 1
        if i < 0 or i in done:
            continue
        done.add(i)
        kind, name = DECL.match(lines[i]).groups()
        j = i + 1
        while j < len(lines) and not (lines[j] and not lines[j][0].isspace() and TOP.match(lines[j])):
            j += 1
        body = "\n".join(lines[i:j])
        k = body.find(":= by")
        if k < 0:
            k = body.find(":=")
        rel = os.path.relpath(path, TREE)
        if kind in ("def", "abbrev", "instance") or k < 0:
            log.write(f"round {rnd}: {rel}:{ln} {kind} {name}: CANNOT SORRY ({msg[:120]})\n")
            continue
        lines[i:j] = (body[:k] + ":= by sorry  -- MUTATION: proof broke\n").split("\n")
        log.write(f"round {rnd}: {rel}:{ln} {kind} {name}: {msg[:160]}\n")
    open(path, "w").write("\n".join(lines))


def main():
    with open(LOGFILE, "a") as log:
        for rnd in range(1, 25):
            r = subprocess.run(["nice", "-n", "10", "lake", "build", "Strip"], cwd=TREE,
                               capture_output=True, text=True)
            out = r.stdout + r.stderr
            errs = sorted(set(ERROR.findall(out)))
            if not errs:
                log.write(f"round {rnd}: build ok={r.returncode == 0}\n")
                if r.returncode != 0:
                    log.write(out[-3000:] + "\n")
                break
            byfile = {}
            for f, ln, msg in errs:
                byfile.setdefault(f, []).append((int(ln), msg))
            for f, items in byfile.items():
                sorry_out(os.path.join(TREE, f), items, rnd, log)
            log.flush()


if __name__ == "__main__":
    TREE, LOGFILE = sys.argv[1], sys.argv[2]
    main()
