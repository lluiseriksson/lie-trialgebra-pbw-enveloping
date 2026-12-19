"""Verify verbatim parity between paper/main.tex tables and Lean / JSON artifacts."""
from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def parse_audit_output(audit_path: Path) -> list[tuple[str, str]]:
    rows: list[tuple[str, str]] = []
    for raw in audit_path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line.startswith("'"):
            continue
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m_none:
            rows.append((m_none.group(1), "none"))
            continue
        m_ax = re.match(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", line)
        if m_ax:
            rows.append((m_ax.group(1), m_ax.group(2).strip()))
            continue
        raise ValueError(f"Unrecognized AuditAxioms line: {line}")
    return rows


def parse_tex_lean_table(tex: str) -> list[tuple[str, str]]:
    m = re.search(r"\\label\{tab:lean-audit\}(.*?)\\end\{longtable\}", tex, re.S)
    assert m, "Missing tab:lean-audit"
    rows: list[tuple[str, str]] = []
    for raw in m.group(1).splitlines():
        line = raw.strip()
        if not line.startswith("TriLiePBW."):
            continue
        parts = line.rstrip("\\").strip().split("&")
        assert len(parts) == 2, f"Bad row: {line}"
        decl = parts[0].strip().replace(r"\_", "_")
        ax = parts[1].strip()
        rows.append((decl, ax))
    return rows


def parse_tex_dims_table(tex: str) -> list[tuple[int, int, int, int, int, int, int]]:
    m = re.search(r"\\label\{tab:dims\}(.*?)\\end\{table\}", tex, re.S)
    assert m, "Missing tab:dims"
    rows = []
    for raw in m.group(1).splitlines():
        line = raw.strip()
        if re.match(r"^[1-4]\s*&", line):
            cells = [int(c.strip()) for c in line.rstrip("\\").strip().split("&")]
            assert len(cells) == 7, f"Bad dims row: {line}"
            rows.append(tuple(cells))
    return rows


def main() -> None:
    tex_path = ROOT / "paper" / "main.tex"
    tex = tex_path.read_text(encoding="utf-8")
    audit_path = ROOT / "results" / "lean_audit.txt"
    vzf_path = ROOT / "results" / "verify_zero_float.json"
    hp_path = ROOT / "results" / "hp_check.json"

    audit_rows = parse_audit_output(audit_path)
    tex_lean_rows = parse_tex_lean_table(tex)
    assert len(audit_rows) == 38, f"Expected 38 audited declarations, got {len(audit_rows)}"
    assert tex_lean_rows == audit_rows, (
        f"Lean table mismatch!\nTEX:   {tex_lean_rows}\nAUDIT: {audit_rows}"
    )

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for decl, ax in audit_rows:
        if ax != "none":
            for a in (x.strip() for x in ax.split(",")):
                assert a in allowed, f"Disallowed axiom {a} in {decl}"

    vzf = json.loads(vzf_path.read_text(encoding="utf-8"))
    dims_rows = parse_tex_dims_table(tex)
    assert len(dims_rows) == 4
    for n, basis, rel, fd, rk, pred, fub in dims_rows:
        entry = vzf["free_trilie_dims"][f"n={n}"]
        assert basis == entry["canon_basis"], f"n={n} basis mismatch"
        assert rel == entry.get("relations", 0), f"n={n} rel mismatch"
        assert fd == entry["free_dim_Q"], f"n={n} free_dim_Q mismatch"
        assert rk == entry["rank_TriAss_Q"], f"n={n} rank_TriAss_Q mismatch"
        assert pred == entry["expected"], f"n={n} pred mismatch"
        assert fub == vzf["generating_functions"]["dim_ComTriDend_Fubini"][n - 1]

    # Check key counts referenced in prose
    assert str(vzf["triass_11_axioms"]["triass_axiom_checks"]) in tex
    assert str(vzf["witnesses_and_pbw"]["U_L3_derivation_comm_checks"]) in tex
    assert f"{vzf['witnesses_and_pbw']['U_L3_pbw_axiom_checks']:,}".replace(",", "{,}") in tex
    assert "Lluis Eriksson" in tex
    assert "Lluís" not in tex
    assert "axiom-free" not in tex.lower()
    assert "\u2014" not in tex and "\u2013" not in tex
    assert tex.replace("--fresh", "").count("--") == 0

    hp = json.loads(hp_path.read_text(encoding="utf-8"))
    assert hp["status"] == "PASS"

    print(f"PARITY PASS: {len(audit_rows)} Lean rows, 4 dim rows, prose counts, and dash/author checks OK.")


if __name__ == "__main__":
    main()
