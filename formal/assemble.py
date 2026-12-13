"""Build or compare the single-file Lean supplement."""

from pathlib import Path
import argparse

root = Path(__file__).resolve().parents[1]
out = root / "submission" / "Solution.lean"


def source():
    imports = []
    parts = []
    for name in ("Variance", "Jacobi", "Network"):
        text = (root / "formal" / (name + ".lean")).read_text()
        lines = text.splitlines()
        while lines[0].startswith("import "):
            imports.append(lines.pop(0))
        parts.append("\n".join(lines).strip())
    head = """/-!
PC-621. Partial formal supplement to Jinbo Zhang's paper on rotor networks.
This file checks the integral bound and local series coefficient inequality,
the matrix theorem, and the infinite-label transfer rule. The unrestricted
rotor conjecture and the analytic identification of the labels with Gibbs
integrals are outside the statements proved here.
-/"""
    return (
        "\n".join(sorted(set(imports)))
        + "\n\n"
        + head
        + "\n\n"
        + "\n\n".join(parts)
        + "\n"
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--write", action="store_true")
    if cli.parse_args().write:
        out.write_text(source())
    if out.read_text() != source():
        raise SystemExit("Lean sources differ")
    print("Single-file formal supplement matches the three modules.")
