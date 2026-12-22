"""Vector diagram of an excursion through a cubic driver in t.

The graph is only an illustration of the scalar ODE. Backward Euler in
inward distance gives a quadratic with a specified sign of the gap.
No computer observation from this plot enters the proof.
"""
from math import sqrt
from pathlib import Path
from common import canvas as Canvas
from reportlab.lib.colors import HexColor
import sys

path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("excursion.pdf")
mu = 0.001
def profile(t):
    return (t-1)*(t-1/6)**2

def trace(n, sample=800):
    step = 4*mu/n
    up = lo = 0.
    data = [(1.,0.,0.,0.)]
    for i in range(1,n+1):
        t = 1.-i/n
        p = profile(t)
        up = (up+p+sqrt((up-p)**2+step))/2
        lo = (lo+p-sqrt((lo-p)**2+step))/2
        if i%(n//sample) == 0:
            data.append((t,p,up,lo))
    return data

data = trace(128000)
assert max(abs(x-y) for v,w in zip(data,trace(64000)) for x,y in zip(v,w)) < 8e-5
c = Canvas(str(path),pagesize=(468,148),invariant=True)
c.setTitle("An upper and lower graph in the squared horizontal coordinate")
def pos(t,x):
    return 53+380*t,104+730*x

cols = ["#182e45","#156769","#9e3733"]
c.setFillColor(HexColor('#526477'))
c.setFont("MathItalic",11)
c.setStrokeColor(HexColor("#d4dce2"))
c.setLineWidth(.6)
c.line(*pos(0,0),*pos(1,0))
for t, name in [(0,"0"),(1/6,"1/6"),(13/18,"13/18"),(1,"T")]:
    x = pos(t,0)[0]
    c.line(x,16,x,137)
    c.drawCentredString(x,3,name)
c.drawString(450,3,"t")
c.setLineJoin(1)
# The two curves come very close on one leg, so show the driver dashed.
for i in [2,3,1]:
    color=HexColor(cols[i-1])
    c.setStrokeColor(color)
    c.setFillColor(color)
    c.setLineWidth(1.45 if i==1 else 2.1)
    c.setDash([3,2] if i==1 else [])
    line=c.beginPath()
    line.moveTo(*pos(data[0][0], data[0][i]))
    for row in data[1:]:
        line.lineTo(*pos(row[0],row[i]))
    c.drawPath(line)
    c.setDash([])
    y=pos(0,data[-1][i])[1]
    c.setFont("Sans",10)
    c.drawRightString(45,y-3,["Profile","Upper","Lower"][i-1])
c.setFillColor(HexColor(cols[0]))
c.circle(*pos(1,0),2.8,fill=1,stroke=0)
c.showPage()
c.save()
