"""Embedded fonts for the article illustrations. Requires ReportLab."""
import os
from pathlib import Path

from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas


def canvas(*args, **kwargs):
    fonts = [
        ("Sans", "arial.ttf", "LiberationSans-Regular.ttf"),
        ("SansBold", "arialbd.ttf", "LiberationSans-Bold.ttf"),
        ("MathItalic", "timesi.ttf", "LiberationSerif-Italic.ttf"),
        ("MathBold", "timesbi.ttf", "LiberationSerif-BoldItalic.ttf"),
    ]
    if "PLOT_FONTS" in os.environ:
        folder = Path(os.environ["PLOT_FONTS"])
    elif os.name == "nt":
        folder = Path(os.environ["WINDIR"]) / "Fonts"
    else:
        folder = Path("/usr/share/fonts/truetype/liberation2")
    for name, win, other in fonts:
        file = folder / win if (folder / win).is_file() else folder / other
        if not file.is_file():
            raise FileNotFoundError(f"Set PLOT_FONTS to a directory with {win} or {other}")
        pdfmetrics.registerFont(TTFont(name, str(file)))
    drawing = Canvas(*args, initialFontName="Sans", **kwargs)
    drawing.setAuthor("")
    drawing.setCreator("ReportLab")
    return drawing
