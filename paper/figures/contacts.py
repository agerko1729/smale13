"""Plot the alternating flat contacts in Appendix A. Requires ReportLab."""
from math import cos, acos, log, exp, pi
from pathlib import Path
from common import canvas as Canvas
from reportlab.lib.colors import HexColor
import sys

out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("contacts.pdf")
p, k = 16, 7
a = 3*p+2.5
mid = a/(a+p)
def s(t):
    return exp(a*log(t/mid)+p*log((1-t)/(1-mid))) if 0 < t < 1 else 0
def h(t):
    u = cos(k*acos(min(1, s(t))))
    return (3*u-u**3)/2
def hit(i, end):
    l, r = mid, end
    for _ in range(60):
        y=(l+r)/2
        if s(y)>cos(pi*i/k):
            l=y
        else:
            r=y
    return (l+r)/2

c=Canvas(str(out),pagesize=(468,99),invariant=True)
c.setTitle("Alternating contacts of the normalized odd background")
low, high=.54,.94
def pt(t,z):
    return 27+421*(t-low)/(high-low), 55+35*z
c.setStrokeColor(HexColor("#aebfcb"))
c.setFillColor(HexColor("#526477"))
c.setLineWidth(.55)
c.setFont("Sans",9)
for v in (-1,0,1):
    c.line(*pt(low,v),*pt(high,v))
    c.drawRightString(21,pt(low,v)[1]-3,str(v))
for u in (.55,.60,.65,.70,.75,.80,.85,.90):
    x=pt(u,-1)[0]
    c.line(x,17,x,20)
    c.drawCentredString(x,4,f"{u:.2f}")
c.setFont("MathItalic",12)
c.drawString(456,4,"t")
c.setLineWidth(1.65)
c.setLineJoin(1)
c.setStrokeColor(HexColor("#156769"))
curve=c.beginPath()
curve.moveTo(*pt(low,h(low)))
for i in range(1,1601):
    u=low+(high-low)*i/1600
    curve.lineTo(*pt(u,h(u)))
c.drawPath(curve)
c.setLineWidth(.8)
c.setStrokeColor(HexColor("#ffffff"))
c.setFillColor(HexColor("#9e3733"))
for i in range(4):
    for t in ([mid] if i==0 else [hit(i,0), hit(i,1)]):
        assert low<t<high and abs(h(t)-(-1)**i)<1e-9
        c.circle(*pt(t,(-1)**i),3,stroke=1,fill=1)
c.showPage()
c.save()
