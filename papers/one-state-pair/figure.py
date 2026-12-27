"""Draw the vector figure in paper.tex with ReportLab 4.4.9."""
from pathlib import Path
import reportlab
from reportlab import rl_config
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor as color

ink = color("#142E46")
sea = color("#006761")
slate = color("#465D71")
pale = color("#DCEFEA")
mist = color("#E9EFF4")
rule = color("#B4C4CE")
white = color("#FFFFFF")

def draw(destination):
    # Store the compressed page directly to preserve the binary PDF in Git.
    rl_config.useA85 = False
    # The two fonts ship with ReportLab. Embed subsets for offline readers.
    fonts = Path(reportlab.__file__).resolve().parent / "fonts"
    pdfmetrics.registerFont(TTFont("Vera", str(fonts / "Vera.ttf")))
    pdfmetrics.registerFont(TTFont("Vera-Bold", str(fonts / "VeraBd.ttf")))
    pdf = canvas.Canvas(str(destination), pagesize=(450, 164),
                        invariant=1, initialFontName="Vera")
    pdf.setTitle("Endpoint pairs and word lengths for a window of width four")
    pdf.setAuthor("Preprint 346")

    def label(x, y, text, size=10, font="Vera", fill=ink, centre=False):
        pdf.setFillColor(fill)
        pdf.setFont(font, size)
        width = pdfmetrics.stringWidth(text, font, size)
        start = x - width / 2 if centre else x
        if start < 0 or start + width > 450:
            raise ValueError(f"Label outside the figure: {text}")
        print_at = pdf.drawCentredString if centre else pdf.drawString
        print_at(x, y, text)

    def line(x1, y1, x2, y2, fill=ink, width=0.65):
        pdf.setStrokeColor(fill)
        pdf.setLineWidth(width)
        pdf.line(x1, y1, x2, y2)

    def rectangle(x, y, w, h, fill):
        pdf.setFillColor(fill)
        pdf.rect(x, y, w, h, fill=1, stroke=0)

    # An example with i = 1 and j = 2.
    left = 13
    stride = 27
    right = 329
    rectangle(left, 115, 4*stride, 18, mist)
    rectangle(left+4*stride, 115, right-left-4*stride, 18, pale)
    rectangle(right, 115, 4*stride, 18, mist)
    for start in (left, right):
        for k in range(5):
            x = start + stride*k
            line(x, 115, x, 133, rule)
            if k < 4:
                label(x, 102, str(k), 9, fill=slate, centre=True)
    label(225, 120.6, "central block of n letters", 10.5, "Vera-Bold", sea, True)
    a = left + stride
    b = right + 2*stride
    line(a, 144, b, 144, sea, 1.3)
    for x in (a,b):
        line(x, 115, x, 146, sea, 1.3)
        pdf.setFillColor(sea)
        pdf.circle(x, 144, 2.6, fill=1, stroke=0)
    label(a, 151, "start s", 10.5, "Vera-Bold", sea, True)
    label(b, 151, "end t", 10.5, "Vera-Bold", sea, True)
    label(214, 151, "length n + 5", 10.5, "Vera", ink, True)
    label(168, 102, "left offset i", 9.5, fill=slate, centre=True)
    label(282, 102, "right offset j", 9.5, fill=slate, centre=True)
    line(0, 94, 450, 94, rule)

    def matrix(x, diagonal):
        for i in range(4):
            for j in range(4):
                cell = 4-i+j
                y = 3 + 20*(3-i)
                use = not diagonal or i == j
                shade = sea if cell == 4 else (pale if use else mist)
                rectangle(x+20*j, y, 19.1, 19.1, shade)
                if use:
                    label(x+20*j+9.55, y+6, str(cell), 10.5,
                          "Vera-Bold" if i == j else "Vera",
                          white if i == j else ink, True)

    matrix(0, False)
    matrix(232, True)
    for x, title, lines in [
        (90, "All pairs", ["Sixteen samples", "at seven lengths.", "The middle length", "occurs four times."]),
        (322, "Aligned pairs", ["Four samples,", "all at length n + 4.", "Stationarity gives", "one conditional law."])
    ]:
        label(x, 71, title, 11.25, "Vera-Bold", sea)
        for j, text in enumerate(lines):
            label(x, 52-13.6*j, text, 10.0)
    pdf.showPage()
    pdf.save()

if __name__ == "__main__":
    draw(Path(__file__).with_name("offsets.pdf"))
