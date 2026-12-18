#!/usr/bin/env python3
"""
Exact parity checker between paper/main.tex, verify/zero_float_ledger.json,
verify/hp_ledger.json, lean/AuditAxioms.lean, and tests/test_adversarial.py.
"""

import json
import os
import re

REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
TEX_PATH = os.path.join(REPO, "paper", "main.tex")
ZF_PATH = os.path.join(REPO, "verify", "zero_float_ledger.json")
HP_PATH = os.path.join(REPO, "verify", "hp_ledger.json")
AUDIT_PATH = os.path.join(REPO, "lean", "AuditAxioms.lean")
TEST_PATH = os.path.join(REPO, "tests", "test_adversarial.py")


def main():
    with open(TEX_PATH, "r", encoding="utf-8") as f:
        tex = f.read()
    with open(ZF_PATH, "r", encoding="utf-8") as f:
        zf = json.load(f)
    with open(HP_PATH, "r", encoding="utf-8") as f:
        hp = json.load(f)
    with open(AUDIT_PATH, "r", encoding="utf-8") as f:
        audit_lines = [l.strip() for l in f if l.strip().startswith("#print axioms ")]
    with open(TEST_PATH, "r", encoding="utf-8") as f:
        test_funcs = re.findall(r"^def (test_[a-zA-Z0-9_]+)\(", f.read(), re.M)

    # 1. Single document integrity
    assert tex.count(r"\documentclass") == 1, "Must have exactly one \\documentclass"

    # 2. Canonical author branding (zero accent)
    assert r"\author{Lluis Eriksson}" in tex
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{\i}s" not in tex

    # 3. Zero em-dashes / en-dashes in prose (excluding verbatim blocks and comments)
    in_verb = False
    for ln_no, line in enumerate(tex.splitlines(), 1):
        if r"\begin{verbatim}" in line:
            in_verb = True
            continue
        if r"\end{verbatim}" in line:
            in_verb = False
            continue
        if in_verb:
            continue
        code = line.split("%")[0]
        assert "—" not in code and "–" not in code, f"Unicode dash on line {ln_no}"
        assert "--" not in code, f"Double hyphen '--' in prose on line {ln_no}: {code}"

    # 4. Zero hardcoded 40-hex commit SHA inside main.tex
    assert not re.search(r"\b[0-9a-f]{40}\b", tex), "Hardcoded commit SHA found in main.tex"

    # 5. Parse Lean table cells and match AuditAxioms.lean exact declaration count
    n_audited = len(audit_lines)
    assert n_audited == 46, f"Expected 46 audited Lean theorems, got {n_audited}"
    assert f"46 audited theorems" in tex and f"$46$ audited theorems" in tex
    # Verify per-module breakdown in Table tab:lean sums to n_audited
    lean_tab = tex[tex.index(r"\label{tab:lean}"):tex.index(r"\end{table}", tex.index(r"\label{tab:lean}"))]
    cell_counts = [int(m.group(1)) for m in re.finditer(r"&\s*\$(\d+)\$\s*&", lean_tab)]
    assert cell_counts == [4, 11, 2, 29], f"Unexpected Lean table counts: {cell_counts}"
    assert sum(cell_counts) == n_audited

    # 6. Verify pytest count parity in Table tab:verification
    n_tests = len(test_funcs)
    assert n_tests == 9, f"Expected 9 pytest tests, got {n_tests}"
    assert f"(${n_tests}$ tests)" in tex

    # 7. Verify selected exact numeric ledger constants referenced in main.tex
    assert zf["catalan_series"]["max_degree_checked"] == 20
    assert r"k \le 20" in tex
    assert zf["murray_ex17_symbolic"]["dim"] == 6
    assert zf["murray_ex17_symbolic"]["unrestricted_5param_norm_verified"] is True
    assert zf["murray_ex17_symbolic"]["matches_printed_V"] is True
    assert zf["local_higher_order"]["gf3_dim24_L7_gt_p3_verified"] is True
    assert r"24$-dimensional" in tex and r"L = 7 > p = 3" in tex
    assert len(zf["theorem2_char_barriers"]["char2"]) == 6
    assert [r["p"] for r in zf["theorem2_char_barriers"]["odd_dim40"]] == [3, 5, 7, 11, 13]
    assert all((r["rank_sig"], r["rank_sigp"]) == (16, 20) for r in zf["theorem2_char_barriers"]["odd_dim40"])
    assert all(r["diff"] == 4 for r in zf["theorem2_char_barriers"]["odd_general"])
    assert [r["n"] for r in zf["theorem3_nonlocal"]["Qn_universal"]] == [2, 3, 4, 5, 6]
    assert [r["n"] for r in zf["theorem3_nonlocal"]["A6_cyclotomic"]] == [2, 3, 4, 5, 6]
    assert all(r["full_gram_verified"] is True for r in zf["theorem3_nonlocal"]["A6_cyclotomic"])
    assert zf["theorem3_nonlocal"]["A6_char2_n1_verified"] is True
    assert [r["n"] for r in zf["theorem3_nonlocal"]["Hn_hopf"]] == [2, 3, 4]
    assert hp["dps"] == 50
    assert hp["ex17_max_err"] < 1e-45
    assert all(v < 1e-45 for v in hp["rcyc_max_err"].values())

    print("TEX_PARITY_ALL_PASS")


if __name__ == "__main__":
    main()
