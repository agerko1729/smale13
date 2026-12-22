"""Typeset the vector graph used in Section 2. Requires ReportLab."""
from pathlib import Path
from common import canvas as Canvas
from reportlab.lib.colors import HexColor
import sys

path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("gaussian.pdf")
c = Canvas(str(path), pagesize=(468, 90), invariant=True)
c.setTitle("Normalized values between successive integer samples")
def v(s):
    return sum((-1)**j * 4**(-(s-j)**2) for j in range(8))
def pt(s):
    return 18+61*s, 50+38*v(s)

c.setStrokeColor(HexColor('#cdd6df'))
c.setLineWidth(.6)
c.setFillColor(HexColor('#526477'))
c.setFont('Sans', 9.2)
for i in range(8):
    x,y = pt(i)
    c.line(x, 14, x, 85)
    c.drawCentredString(x,3,str(i))
c.setFont('MathItalic',11)
c.drawString(459,3,"s")
c.setStrokeColor(HexColor('#8999aa'))
c.setLineWidth(.9)
c.line(8,50,456,50)
c.setLineJoin(1)
c.setLineWidth(2)
c.setStrokeColor(HexColor('#156769'))
curve=c.beginPath()
curve.moveTo(*pt(0.0))
for i in range(1,561):
    curve.lineTo(*pt(i/80))
c.drawPath(curve)
c.setStrokeColor(HexColor('#FFFFFF'))
c.setLineWidth(.9)
c.setFillColor(HexColor('#9E3733'))
for j in range(8):
    c.circle(*pt(j),3.5,stroke=1,fill=1)
c.showPage()
c.save()
