#!/usr/bin/env python3
"""Print Lean source with comments and string literals blanked out (line numbers preserved).

Used by audit_axioms.sh so the forbidden-token scan inspects code only (a docstring saying
"partial milestones" is not a `partial def`). Handles nested /- -/ block comments and `--`.
"""
import sys

def strip(src: str) -> str:
    out, i, depth, n = [], 0, 0, len(src)
    in_str = False
    while i < n:
        c = src[i]
        two = src[i:i + 2]
        if depth == 0 and not in_str:
            if two == "/-":
                depth = 1; out.append("  "); i += 2; continue
            if two == "--":
                while i < n and src[i] != "\n":
                    out.append(" "); i += 1
                continue
            if c == '"':
                in_str = True; out.append(" "); i += 1; continue
            out.append(c); i += 1; continue
        if in_str:
            if c == "\\" and i + 1 < n:
                out.append("  "); i += 2; continue
            if c == '"':
                in_str = False
            out.append("\n" if c == "\n" else " "); i += 1; continue
        # inside block comment
        if two == "/-":
            depth += 1; out.append("  "); i += 2; continue
        if two == "-/":
            depth -= 1; out.append("  "); i += 2; continue
        out.append("\n" if c == "\n" else " "); i += 1
    return "".join(out)

if __name__ == "__main__":
    for path in sys.argv[1:]:
        with open(path, encoding="utf-8") as f:
            for ln, line in enumerate(strip(f.read()).split("\n"), 1):
                print(f"{path}:{ln}:{line}")
