"""Draw four vector diagrams for the paper. Usage: python schematics.py DIRECTORY"""
from math import sin, cos, pi, atan2
from pathlib import Path
import sys

from common import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.pdfmetrics import stringWidth

out = Path(sys.argv[1])
ink, teal, wine, ash, gridline, mint, rose, mist, white = map(
    HexColor, ("#182E45", "#156769", "#9E3733", "#405668", "#A6BCC3",
               "#E0F0EB", "#F6E7E3", "#EBF1F5", "#FFFFFF"))

def begin(name, h, title):
    global page
    page = canvas(str(out / (name + ".pdf")), pagesize=(468,h), invariant=1)
    page.setTitle(title)
    page.setLineCap(1)
    page.setLineJoin(1)

def stop():
    page.showPage()
    page.save()

def line(x, y, xx, yy, color=ink, width=1):
    page.setLineWidth(width)
    page.setStrokeColor(color)
    page.line(x, y, xx, yy)

def label(x, y, s, size=10.4, color=ink, font="Sans", center=True):
    page.setFillColor(color)
    page.setFont(font, size)
    if center:
        page.drawCentredString(x, y, s)
    else:
        page.drawString(x, y, s)

def math(x, y, s, color=ink, size=14):
    """Each underscore introduces a one-character subscript."""
    text = []
    sub = False
    for ch in s:
        if ch == "_":
            sub = True
            continue
        n = size*(.72 if sub else 1)
        offset = -0.24*size if sub else 0
        font = "MathItalic" if ch.isalpha() else "Sans"
        text.append((ch,n,offset,font,stringWidth(ch,font,n)))
        sub = False
    x -= sum(v[-1] for v in text)/2
    for ch, n, offset, font, step in text:
        label(x,y+offset,ch,n,color,font,False)
        x += step

def dot(x,y,r,color):
    page.setFillColor(color)
    page.circle(x,y,r,stroke=0,fill=1)

def box(x,y,w,h,fill,r=3):
    page.setFillColor(fill)
    page.roundRect(x,y,w,h,r,fill=1,stroke=0)

def head(x,y,theta,col,size=7):
    p = page.beginPath()
    p.moveTo(x,y)
    for sign in (-1,1):
        p.lineTo(x-size*cos(theta)+sign*.5*size*sin(theta),
                 y-size*sin(theta)-sign*.5*size*cos(theta))
    p.close()
    page.setFillColor(col)
    page.drawPath(p,stroke=0,fill=1)

def edge(x,y,X,Y,col,frac=.77,dashed=False):
    if dashed:
        page.setDash(4,2.5)
    line(x,y,X,Y,col,1.6)
    page.setDash()
    head(x+frac*(X-x),y+frac*(Y-y),atan2(Y-y,X-x),col)

def grid():
    begin("grid",160,"One pairing in a square of vertices")
    for p,title in enumerate(["Two tagged edges","Row contraction","Column contraction"]):
        l = 33+p*154
        label(l+43,145,title,11.5,ink,"SansBold")
        xx = [l+j*28 for j in range(4)]
        yy = [110-i*24 for i in range(4)]
        if p == 1:
            for j,y in enumerate(yy):
                box(l-9,y-9,102,18,[mint,mist,mist,rose][j])
        if p == 2:
            for i,x in enumerate(xx):
                box(x-10,29,20,90,[mint,mist,mist,rose][i])
        if p == 0:
            for x in xx:
                line(x,38,x,110,gridline,.5)
            for y in yy:
                line(l,y,l+84,y,gridline,.5)
        for i in range(4):
            for j in range(4):
                dot(xx[j], yy[i], 2.0,gridline)
        if p==0:
            edge(l,110,l+84,38,teal)
            edge(l+84,110,l,38,wine,dashed=True)
        elif p==1:
            edge(l+42,110,l+42,38,ink)
        else:
            edge(l,74,l+84,74,ink)
        for i,j,ch in [(0,0,"a"),(0,3,"b"),(3,3,"c"),(3,0,"d")]:
            dot(xx[j],yy[i],9.1,teal if ch in "ac" else wine)
            label(xx[j],yy[i]-4,ch,13.5,white,"MathBold")
        if p<2:
            math(l-20,106,"i",size=14)
            math(l-20,34,"k",size=14)
        if p!=1:
            math(l,125,"j",size=14)
            math(l+84,125,"l",size=14)
        if p==0:
            line(l-15,11,l+1,11,teal,1.6)
            label(l+6,8,"tag 0",10,ink,"Sans",False)
            page.setDash(4,2.5)
            line(l+51,11,l+67,11,wine,1.6)
            page.setDash()
            label(l+72,8,"tag 1",10,ink,"Sans",False)
        else:
            label(l+43,8,["","weight s","weight 2L − s"][p],11,ink)
    stop()

def tree():
    begin("tree",208,"Opening a tree of sums and products for sixteen vertices")
    x = 85
    step = 29
    y = 193
    legend = [
        "Sum over graphs and final label assignments",
        "Product of two final table entries",
        "Sum over old labels in one table",
        "Product of two entries from the previous level",
        "Sum over old labels in one of those tables",
        "Product of four original table entries",
        "Monomials, with a separate copy at each leaf",
    ]
    line(182,8,182,200,gridline,.65)
    def node(x,y,s,chosen=True):
        fill = (teal if s=="+" else ink) if chosen else mist
        text = white if chosen else ash
        if s==".":
            dot(x,y,4.4,ink)
        else:
            dot(x,y,9.5,fill)
            label(x,y-4.6,s,14.2,text,"SansBold")
    for j,s in enumerate(legend):
        label(197, y-j*step-4, s,11.2, ink, "SansBold" if j==0 else "Sans",False)
    for i in range(3):
        pos = y - 2*step*i
        dx = (-53,53,53)[i]
        # Only one summand is opened. Other summands are indicated by three dots.
        line(x,pos,x,pos-step,teal,1.45)
        line(x,pos,x+dx*.74,pos-step+5,gridline,1)
        for j in (-1,0,1):
            dot(x+dx+5*j,pos-step,1.2,ash)
        if i<2:
            children = [x, x+(65 if i==0 else -65)]
        else:
            children = [x-60,x-20,x+20,x+60]
        for child in children:
            line(x,pos-step,child,pos-step*2,
                 ink if i==2 or child==x else gridline,1.3)
        node(x,pos,"+")
        node(x,pos-step,"×")
        for child in children:
            if i==2:
                node(child,pos-step*2,".")
            elif child!=x:
                node(child,pos-step*2,"+",False)
    stop()

def schedule():
    begin("schedule",152,"One turn with three Poisson pulses")
    x0, x1, y0, h = 27,441,29,89
    a = .85
    x = lambda theta: x0 + (x1-x0)*theta/(2*pi)
    def y(theta,m):
        return y0+h*(1-a)**2/((1-a)**2+4*a*sin((theta-m)/2)**2)
    centers = [pi/3, pi, 5*pi/3]
    for j,m in enumerate(centers):
        box(x(m-pi/6), y0, x(pi/3)-x(0), 99, [mint,mist,rose][j],1)
        math(x(m),134,"I_"+str(j+1),size=14)
        math(x(m),8,"θ_"+str(j+1),size=14)
    line(x0,y0-3,x0,y0+h,gridline,.75)
    line(x0,y0,x1+5,y0,ink,.9)
    head(x1+9,y0,0,ink,6)
    for xx,s in [(x0,"0"),(x1,"2π")]:
        math(xx,8,s,size=13)
    for j,m in enumerate(centers):
        color=[teal,ink,wine][j]
        # The vertical coordinate is in units of the common peak height.
        p=page.beginPath()
        p.moveTo(x(0),y(0,m))
        for i in range(1,901):
            t = 2*pi*i/900
            p.lineTo(x(t),y(t,m))
        page.setStrokeColor(color)
        page.setLineWidth(1.55)
        page.drawPath(p)
        math(x(m)+20,102,"p_"+str(j+1),color)
    stop()

def closed():
    begin("closed",220,"Two excursions joined at both crossings")
    cx, top, bottom = 225,183,36
    line(cx,bottom-8,cx,top+10,gridline,1)
    math(cx+21,156,"x = 0",ash,12)
    math(cx,199,"B_+(s) = B_−(s′)",size=14)
    math(cx,11,"M_kℓ_+(s) = M_kℓ_−(s′)",size=14)
    dot(cx,91,3.4,ink)
    math(cx+31,87,"(0, F(0))",ink,12)
    def half(side,w,turn,col):
        for half in (1,-1):
            height=top-turn if half==1 else turn-bottom
            def point(a):
                return cx + side*w*sin(a), turn + half*height*cos(a)
            p=page.beginPath()
            p.moveTo(*point(0))
            for i in range(1,80):
                p.lineTo(*point(i*pi/158))
            page.setStrokeColor(col)
            page.setLineWidth(2)
            page.drawPath(p)
            t=.72
            v=side*half
            tangent=atan2(-v*half*height*sin(t), v*side*w*cos(t))
            head(*point(t),tangent,col,10)
        dot(cx+side*w,turn,3.6,col)
    half(1,127,124,teal)
    half(-1,117,114,wine)
    for t in (top,bottom):
        dot(cx,t,4,ink)
    line(91,114,103,114,gridline,.8)
    line(356,124,371,124,gridline,.8)
    label(48,124,"Left turn",11,wine,"SansBold")
    math(48,103,"s′ = φ_k(s)",wine,15)
    label(409,134,"Right turn",11,teal,"SansBold")
    math(409,114,"s",teal,16)
    stop()

for fn in (grid,tree,schedule,closed):
    fn()
