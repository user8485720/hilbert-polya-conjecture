"""Redraw spectral-branches.svg and ritz-residuals.svg using the archived JSON."""
import json
import math
from pathlib import Path
from xml.etree import ElementTree as ET

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "09_prime_only_spectral_numerics" / "prime_eigenvalues.json"
PAPER, INK, MUTED = "#ffffff", "#172e42", "#435969"
TEAL, RUST, GRID = "#006d71", "#a04426", "#d5dfe3"
SANS, SERIF = "Arial, Helvetica, sans-serif", "Georgia, 'Times New Roman', serif"
WIDTH = 780
SUPERSCRIPT = str.maketrans("-0123456789", "⁻⁰¹²³⁴⁵⁶⁷⁸⁹")


def element(parent, tag, **attrs):
    return ET.SubElement(parent, tag, {k.replace("_", "-"): str(v) for k, v in attrs.items()})


def label(parent, x, y, line, *, size=17, fill=INK, font=SANS, anchor="start", weight=400):
    node = element(parent, "text", x=x, y=y, fill=fill, font_size=size,
                   font_family=font, text_anchor=anchor, font_weight=weight)
    node.text = line
    return node


def rule(parent, x1, y1, x2, y2, color=GRID, width=1, **attrs):
    element(parent, "line", x1=x1, y1=y1, x2=x2, y2=y2,
            stroke=color, stroke_width=width, **attrs)


def figure(height, title, description):
    root = ET.Element("svg", xmlns="http://www.w3.org/2000/svg", width=str(WIDTH),
                      height=str(height), viewBox=f"0 0 {WIDTH} {height}", role="img",
                      attrib={"aria-labelledby": "title desc"})
    element(root, "title", id="title").text = title
    element(root, "desc", id="desc").text = description
    element(root, "rect", width=WIDTH, height=height, fill=PAPER)
    label(root, 28, 46, title, size=34, font=SERIF)
    return root


def save(root, name):
    ET.indent(root)
    (HERE / name).write_bytes(ET.tostring(root, encoding="utf-8", xml_declaration=True) + b"\n")


def circle(parent, x, y, radius, fill, stroke="none", width=0):
    element(parent, "circle", cx=x, cy=y, r=radius, fill=fill, stroke=stroke, stroke_width=width)


def signed(value):
    return f"{value:+.3f}".replace("-", "−")


def scientific(value):
    mantissa, exponent = f"{value:.1e}".split("e")
    return f"{mantissa} × 10{str(int(exponent)).translate(SUPERSCRIPT)}"


def draw_branches(characters):
    root = figure(564, "Ritz values on either side of zero",
                  "First residual-filtered Ritz value and first reference sample on each sign "
                  "branch at support width 8.5. Four real characters give mirrored pairs. "
                  "For the complex characters modulo 5 and 7 the pairs are unequal in magnitude.")
    label(root, 29, 77, "First retained Ritz value on each sign branch at support width T = 8.5.", size=19)
    circle(root, 35, 110, 6, PAPER, INK, 2)
    label(root, 49, 116, "Reference ordinate", size=16)
    circle(root, 219, 110, 3.2, INK)
    label(root, 231, 116, "Ritz value", size=16)
    rule(root, 28, 136, 752, 136)

    rows = [
        ("zeta", "ζ", 190),
        ("chi_m3", "χ₋₃", 232),
        ("chi_m4", "χ₋₄", 274),
        ("chi_5_real", "χ₅ (quadratic)", 316),
        ("chi_5_1", "χ(2) = i", 395),
        ("chi_7_1", "χ(3) = exp(2πi/3)", 437),
    ]

    def pos(ordinate):
        return 466 + 15.4 * ordinate

    axis_y = 462
    for tick in range(-15, 16, 5):
        tick_x = pos(tick)
        rule(root, tick_x, 174, tick_x, axis_y, "#8798a2" if tick == 0 else GRID,
             1.3 if tick == 0 else 1, stroke_dasharray="none" if tick == 0 else "2 5")
        tick_label = str(tick) if tick == 0 else f"{tick:+d}".replace("-", "−")
        label(root, tick_x, axis_y + 23, tick_label, size=16, anchor="middle", fill=MUTED)
    rule(root, pos(-15), axis_y, pos(15), axis_y)
    label(root, 466, 511, "Signed ordinate", size=18, anchor="middle")
    label(root, 28, 163, "Real characters", size=18, weight=700, fill=TEAL)
    label(root, 28, 363, "Complex characters", size=18, weight=700, fill=RUST)
    max_difference = 0
    for key, name, y in rows:
        character = characters[key]
        run = character["trajectories"]["8.5"]
        color = TEAL if character["is_real"] else RUST
        label(root, 29, y + 6, name, size=20, font=SERIF)
        if not character["is_real"]:
            label(root, 228, y + 5, f"q = {character['q']}", size=15, fill=MUTED, anchor="end")
        for sign, branch, reference in (
            (-1, "certified_negative_desc", "reference_first_5_neg_desc"),
            (1, "certified_positive", "reference_first_5_pos"),
        ):
            ritz = run[branch][0]["eigenvalue"]
            ref = character[reference][0]
            max_difference = max(max_difference, abs(ritz - ref))
            x = pos(ritz)
            rule(root, pos(0), y, x, y, color, 1.6)
            circle(root, pos(ref), y, 6.7, PAPER, color, 2)
            circle(root, x, y, 2.8, INK)
            label(root, x + 12 * sign, y + 5.5, signed(ritz), size=16,
                  anchor="start" if sign == 1 else "end")
    label(root, 28, 546, f"Rings and dots overlap at this scale. The largest separation is {scientific(max_difference)}.",
          size=17, fill=MUTED)
    save(root, "spectral-branches.svg")


def draw_residuals(character):
    root = figure(562, "Reference error and continuum residual",
                  "For the first positive Ritz value of the complex character modulo 5, "
                  "the residual estimate is several orders of magnitude larger than its "
                  "observed reference error at each support width. Both series attain "
                  "their lowest displayed value at width 7 and rise at width 8.5.")
    label(root, 29, 78, "First positive Ritz value for the character modulo 5 with χ(2) = i.", size=19)

    def marker(x, y, residual):
        if residual:
            element(root, "rect", x=x-5.5, y=y-5.5, width=11, height=11,
                    fill=PAPER, stroke=RUST, stroke_width=2.2)
        else:
            circle(root, x, y, 5.5, TEAL, PAPER, 1.3)

    for x, residual, line in ((41, True, "Continuum residual estimate"), (382, False, "Observed reference error |λ − γ|")):
        rule(root, x-12, 113, x+12, 113, RUST if residual else TEAL, 2,
             stroke_dasharray="5 4" if residual else "none")
        marker(x, 113, residual)
        label(root, x+21, 119, line, size=17, fill=RUST if residual else TEAL, weight=700)
    rule(root, 28, 138, 752, 138)
    label(root, 28, 164, "Magnitude (log scale)", size=16, fill=MUTED)

    def x_pos(width):
        return 119 + (width - 4) * 132

    def y_pos(value):
        return 185 + (-2 - math.log10(value)) * 32

    for exponent in range(-2, -11, -1):
        y = y_pos(10**exponent)
        rule(root, 86, y, 750, y, GRID, 1, stroke_dasharray="none" if exponent % 2 == 0 else "2 5")
        if exponent % 2 == 0:
            label(root, 73, y+5, "10" + str(exponent).translate(SUPERSCRIPT), size=17, fill=MUTED, anchor="end")

    runs = sorted(character["trajectories"].values(), key=lambda run: run["T"])
    for residual in (True, False):
        series = []
        for run in runs:
            if residual:
                value = run["certified_positive"][0]["kb_residual"]
            else:
                value = run["posthoc_validation"]["lowest_pos_abs_err"]
            series.append((x_pos(run["T"]), y_pos(value), value))
        color = RUST if residual else TEAL
        element(root, "polyline", points=" ".join(f"{x},{y}" for x, y, _ in series),
                fill="none", stroke=color, stroke_width=2.4,
                stroke_dasharray="7 5" if residual else "none")
        for x, y, value in series:
            marker(x, y, residual)
            label(root, x, y-12 if residual else y+24, scientific(value),
                  size=16, anchor="middle", fill=color, weight=700)
    for run in runs:
        x = x_pos(run["T"])
        rule(root, x, 441, x, 447, MUTED)
        label(root, x, 467, f"{run['T']:.1f}", size=17, anchor="middle")
    label(root, 417, 494, "Support width T", size=18, anchor="middle")
    rule(root, 28, 512, 752, 512)
    label(root, 28, 543, "The residual estimates use floating-point arithmetic and carry no rigorous error bounds.",
          size=17, fill=MUTED)
    save(root, "ritz-residuals.svg")


if __name__ == "__main__":
    data = json.loads(SOURCE.read_text(encoding="utf-8"))
    draw_branches(data["characters"])
    draw_residuals(data["characters"]["chi_5_1"])
