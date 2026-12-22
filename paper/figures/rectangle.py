"""Rectangle and the two decompositions of its coefficient of order s."""
from pathlib import Path
import sys
from common import canvas as Canvas
from reportlab.lib.colors import HexColor

out = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("rectangle.pdf")
c = Canvas(str(out), pagesize=(468,88), invariant=1)
ink, teal, wine, light, steel = map(HexColor, ["#182E45","#156769","#9E3733","#EEF4F6","#98AFBA"])

def text(x,y,s,color=ink,font="MathItalic",size=12):
    c.setFont(font,size)
    c.setFillColor(color)
    c.drawCentredString(x,y,s)

def line(coords,color,width=1.4):
    c.setStrokeColor(color)
    c.setLineWidth(width)
    c.line(*coords)

def group(x,y,w,h):
    c.setFillColor(light)
    c.setStrokeColor(steel)
    c.setLineWidth(.7)
    c.roundRect(x,y,w,h,4,fill=1)

for p,label in enumerate(["Two diagonal equalities","Group the rows","Group the columns"]):
    x=78+156*p
    text(x,78,label,ink,"SansBold",9)
    if p==0:
        line([x-32,56,x+32,18],teal)
        line([x-32,18,x+32,56],wine)
    elif p==1:
        line([x,23,x,51],ink)
        for y in [5,50]:
            group(x-52,y,104,19)
        text(x+30,34,"weight s",ink,"Sans",9)
    else:
        line([x-27,34,x+27,34],ink)
        for dx in [-52,25]:
            group(x+dx,5,27,64)
        text(x,53,"weight",ink,"Sans",8.5)
        text(x,41,"2L - s",ink,"MathItalic",10.5)
    for dx,y,s in [(-39,56,"a"),(39,56,"b"),(-39,11,"d"),(39,11,"c")]:
        text(x+dx,y,s,teal if s in "ac" else wine,"MathBold")
for x in [156,312]:
    line([x,3,x,84],steel,.35)
c.showPage()
c.setTitle("Row and column factorizations")
c.save()
