"""Generate 3D measured noise sweeps and an exact native report-geometry figure."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Patch
from matplotlib.colors import to_rgb
from mpl_toolkits.mplot3d.art3d import Poly3DCollection, Line3DCollection

ROOT=Path(__file__).resolve().parent.parent
OUT=ROOT/"figures"
data=json.loads((ROOT/"empirical/noise-sweep-results.json").read_text())
rows=data["rows"]
lookup={(r["family"],r["value"],r["noise"],r["N"]):r for r in rows}
assert len(lookup)==2860
plt.rcParams.update({"font.family":"DejaVu Sans","text.color":"#152638",
    "axes.labelcolor":"#152638","figure.facecolor":"white","svg.hashsalt":"O35-sweep-2026-12-25","svg.fonttype":"none"})
def save(fig,name):
    fig.savefig(OUT/f"{name}.png",dpi=340,facecolor="white",metadata={"Description":"MAIS-O35 companion"})
    fig.savefig(OUT/f"{name}.svg",facecolor="white",metadata={"Creator":"MAIS-O35 companion","Date":None})
    plt.close(fig)
colors={0:"#0072B2",5:"#D55E00",20:"#8B4EA2"}
names=[("optimal",0,"Optimal response"),("adversarial",.01,"Legal baseline: δ = 0.01"),("Boltzmann",64,"Boltzmann: β = 64")]
N=np.array([2**e for e in range(4,15)])
noise=np.arange(26)
X,Y=np.meshgrid(np.log2(N),noise)
def clip_at_y(poly, boundary, keep_above):
    """Exact affine clipping of a planar triangle at a constant noise coordinate."""
    if not poly: return []
    out=[]
    for u,v in zip(poly,poly[1:]+poly[:1]):
        inside_u=(u[1]>=boundary if keep_above else u[1]<=boundary)
        inside_v=(v[1]>=boundary if keep_above else v[1]<=boundary)
        if inside_u: out.append(u)
        if inside_u != inside_v:
            t=(boundary-u[1])/(v[1]-u[1])
            w=u+t*(v-u); w[1]=boundary; out.append(w)
    return out

def aligned_mesh(ax,Z,first,lo):
    """One triangulated surface: highlighted bands are parts of its actual faces.

    No independent overlay or depth offset is used. All subfaces are planar
    subdivisions of the same measured triangles, clipped at fixed noise values.
    """
    vertices=np.stack((X,Y,Z),axis=-1)
    polygons=[]; shades=[]
    scales=np.array([1.24/10,1/25,.92/(.22-lo)])
    light=np.array([-.15,-.25,1.]); light/=np.linalg.norm(light)
    for i in range(first,25):
        for j in range(10):
            quad=[vertices[i,j],vertices[i,j+1],vertices[i+1,j+1],vertices[i+1,j]]
            for tri in ([quad[0],quad[1],quad[2]],[quad[0],quad[2],quad[3]]):
                a,b,c=tri
                n=np.cross((b-a)*scales,(c-a)*scales); n/=np.linalg.norm(n)
                intensity=.80+.20*max(0,np.dot(n,light))
                cuts=[float(i),float(i+1)]
                # Narrow bands centered on the marked noise lines; clipped at the domain edge.
                for k in colors:
                    if k<first: continue
                    for x in [k-.26,k+.26]:
                        if i<x<i+1: cuts.append(x)
                cuts=sorted(set(cuts))
                area_sum=0.0
                for lower,upper in zip(cuts,cuts[1:]):
                    poly=clip_at_y(clip_at_y(list(tri),lower,True),upper,False)
                    if len(poly)<3: continue
                    poly=np.asarray(poly)
                    if np.linalg.norm(np.cross(poly[1]-poly[0],poly[2]-poly[0]))<1e-14: continue
                    # Every clipped vertex must lie on its source triangle's plane.
                    normal=np.cross(b-a,c-a)
                    assert np.max(np.abs((poly-a)@normal))<1e-9
                    area_sum+=abs(np.dot(poly[:,0],np.roll(poly[:,1],-1))-np.dot(poly[:,1],np.roll(poly[:,0],-1)))/2
                    mid=(lower+upper)/2
                    color=next((colors[k] for k in colors if k>=first and abs(mid-k)<.26000001),None)
                    polygons.append(poly)
                    shades.append(to_rgb(color) if color else tuple(intensity*np.array(to_rgb("#B6D7DF"))))
                assert abs(area_sum-.5)<1e-9, (i,j,area_sum)
    # Single collection, plane-consistent subdivisions and depth sorting. No floating lines.
    # SVG and PNG use exactly the same geometry.
    collection=Poly3DCollection(polygons,facecolors=shades,edgecolors=shades,
                                linewidths=.20,antialiased=True,zsort="average",zorder=2)
    ax.add_collection3d(collection)
    # Check every reference-line node is exactly one of the unmodified source vertices.
    for k in colors:
        if k<first: continue
        assert np.array_equal(vertices[k,:,0],X[k]) and np.array_equal(vertices[k,:,1],Y[k])
        assert np.array_equal(vertices[k,:,2],Z[k])

def surface(metric, label, filename):
    fig=plt.figure(figsize=(17.2,7.5))
    fig.subplots_adjust(left=.028,right=.964,top=.752,bottom=.16,wspace=.065)
    fig.text(.055,.948,f"{label} across read budget and response noise",fontsize=23,weight="bold")
    fig.text(.055,.906,"Measured 0–25% noise sweep  |  1,000 models per condition  |  11 read caps",fontsize=13,color="#526273")
    for idx,(family,value,title) in enumerate(names):
        ax=fig.add_subplot(1,3,idx+1,projection="3d",computed_zorder=False)
        values=np.array([[lookup[(family,value,int(z)/100,int(n))][metric] for n in N] for z in noise])
        assert np.all((values>0)&(values<=1))
        Z=np.log10(values)
        # Do not connect the noiseless optimal estimator to the distinct noisy estimator.
        first=1 if family=="optimal" else 0
        lo=min(-1,np.floor(Z.min()))
        aligned_mesh(ax,Z,first,lo)
        if first:
            # The only standalone line is a different estimator, explicitly outside the surface.
            ax.plot(X[0],Y[0],Z[0],color=colors[0],linewidth=2.7,marker="o",markersize=3.8,
                    markeredgecolor="white",markeredgewidth=.5,zorder=3)
        ax.set_proj_type("ortho")
        ax.view_init(elev=28,azim=-60)
        ax.set_title(title,fontsize=15,weight="bold",pad=14)
        ax.set_xlabel("Read cap",labelpad=9,fontsize=12)
        ax.set_ylabel("Noise (%)",labelpad=9,fontsize=12)
        ax.set_zlabel("Error",labelpad=9,fontsize=12)
        ax.set_xticks([4,6,8,10,12,14],[16,64,256,"1,024","4,096","16,384"])
        ax.set_yticks([0,5,10,15,20,25],["0%","5%","10%","15%","20%","25%"])
        ax.set_xlim(4,14); ax.set_ylim(0,25)
        # The surface ends at x=14. Explicit vertical guide connects each exact
        # last measured point to that identical noise coordinate on the floor.
        floor=lo-.12
        for k,c in colors.items():
            endpoint=float(np.log10(lookup[(family,value,k/100,16384)][metric]))
            assert endpoint==Z[k,-1] and X[k,-1]==14 and Y[k,-1]==k
            ax.plot([14,14],[k,k],[floor,endpoint],color=c,linestyle=(0,(3,2)),
                    lw=1.5,alpha=.95,zorder=6)
            ax.scatter([14],[k],[floor],s=21,marker="o",color=c,edgecolors="white",linewidths=.6,
                       depthshade=False,zorder=7)
            ax.scatter([14],[k],[endpoint],s=25,marker="o",color=c,edgecolors="white",linewidths=.55,
                       depthshade=False,zorder=7)
        for tick,k in zip(ax.get_yticklabels(),[0,5,10,15,20,25]):
            if k in colors: tick.set_color(colors[k]); tick.set_weight("bold")
        lo=min(-1,np.floor(Z.min())); ax.set_zlim(lo-.12,.1)
        ticks=np.arange(lo,1) if lo>=-5 else np.arange(-12,1,3)
        ticks=[t for t in ticks if t>=lo-.12]
        ax.set_zticks(ticks,[rf"$10^{{{int(t)}}}$" for t in ticks])
        ax.set_box_aspect((1.24,1,.92))
        ax.tick_params(labelsize=10,pad=1)
        ax.get_xticklabels()[-1].set_ha("right")
        ax.get_yticklabels()[0].set_ha("left")
        for axis in [ax.xaxis,ax.yaxis,ax.zaxis]:
            axis.pane.set_facecolor((.975,.985,.99,1))
            axis.pane.set_edgecolor("#D2DCE4")
            axis._axinfo["grid"].update({"color":"#D7E0E6","linewidth":.65})
        if first:
            ax.text2D(.02,-.035,"0% uses separate noiseless algorithm",transform=ax.transAxes,
                      color=colors[0],fontsize=10.5,ha="left")
    fig.legend(handles=[Line2D([0],[0],color=c,lw=4,label=f"{n}% noise (O35)") for n,c in colors.items()],
               loc="upper center",bbox_to_anchor=(.5,.875),ncol=3,frameon=False,fontsize=12.3)
    fig.text(.055,.087,"Dashed guides drop vertically from the final measured points to their exact noise-axis positions. Read and error scales are logarithmic.",fontsize=11.5,color="#526273")
    fig.text(.055,.047,"Different vertical ranges by panel. Three representative families shown; all ten in the data. Regret baseline is not minimax.",fontsize=11.5,color="#526273")
    save(fig,filename)
surface("median","Median recovery error","noise-surface-median")
surface("p95","95th-percentile recovery error","noise-surface-p95")

# Exact example with native utility and rational truth parameters. At delta=3/100,
# the two truths have compatible intervals at EVERY mixed query: the absolute
# score difference is at most 4*delta by convexity over the 16 pure profiles.
delta=F(3,100); b0,b1=F(1,4),F(3,4)
theta1=(F(46,100),b0,b1); theta2=(F(54,100),b0,b1)
def op(p,j):
    return (p,1-p,F(0),F(1))[j]
def gap(x,y):
    return F(3,4)*(2*x-1)*(2*y-1)+F(1,4)*(2*y-1)
def score(theta,i,j):
    a,b0,b1=theta;p=op(a,i)
    return sum((p if x else 1-p)*((1-op((b0,b1)[x],j))*gap(x,0)+op((b0,b1)[x],j)*gap(x,1)) for x in (0,1))
diffs=[abs(score(theta1,i,j)-score(theta2,i,j)) for i,j in product(range(4),repeat=2)]
assert max(diffs)==4*delta
d=max(abs(a-b) for a,b in zip(theta1,theta2)); R=d/2
assert R==F(1,25)
# Native physical reports whose max loss to each truth is <=R:
bounds1=[(v-R,v+R) for v in theta1]
bounds2=[(v-R,v+R) for v in theta2]
overlap=[(max(a,c),min(b,d)) for (a,b),(c,d) in zip(bounds1,bounds2)]
assert overlap==[(F(1,2),F(1,2)),(F(21,100),F(29,100)),(F(71,100),F(79,100))]
def cube(bounds):
    v=np.array(list(product(*[[float(a),float(b)] for a,b in bounds])))
    edges=[]
    for i in range(8):
        for j in range(i+1,8):
            if sum(v[i,k]!=v[j,k] for k in range(3))==1:edges.append([v[i],v[j]])
    faces=[]
    for k in range(3):
        for end in range(2):
            js=[j for j,p in enumerate(v) if p[k]==float(bounds[k][end])]
            # four corners arranged cyclically
            free=[a for a in range(3) if a!=k]
            pts=v[js]
            cent=pts[:,free].mean(axis=0)
            order=np.argsort(np.arctan2(pts[:,free[1]]-cent[1],pts[:,free[0]]-cent[0]))
            faces.append(pts[order])
    return faces,edges
fig=plt.figure(figsize=(11.4,7.2))
fig.text(.06,.95,"Exact 3D report geometry for a compatible native pair",fontsize=18.5,weight="bold")
fig.text(.06,.905,r"Known graph $X\to Y$   •   $\delta=0.03$   •   pair ambiguity floor $F=0.04$",fontsize=12,color="#526273")
ax=fig.add_axes([.04,.18,.70,.68],projection="3d",computed_zorder=False)
for b,c in [(bounds1,"#1476A8"),(bounds2,"#D58A1F")]:
    faces,edges=cube(b)
    ax.add_collection3d(Poly3DCollection(faces,facecolor=c,edgecolor="none",alpha=.10,zorder=1))
    ax.add_collection3d(Line3DCollection(edges,colors=c,linewidths=1.65,alpha=.9,zorder=2))
face=[(.5,.21,.71),(.5,.29,.71),(.5,.29,.79),(.5,.21,.79)]
ax.add_collection3d(Poly3DCollection([face],facecolor="#5BA28B",edgecolor="#23705C",linewidths=2.7,alpha=.62,zorder=3))
for th,c in [(theta1,"#1476A8"),(theta2,"#D58A1F")]:
    ax.scatter(*map(float,th),s=70,c=c,edgecolor="white",linewidth=1.1,depthshade=False,zorder=5)
ax.scatter(.5,.25,.75,s=65,marker="D",c="#205D4E",edgecolor="white",depthshade=False,zorder=6)
ax.set_xlim(.41,.59);ax.set_ylim(.19,.31);ax.set_zlim(.69,.81)
ax.set_box_aspect((.18,.12,.12))
ax.set_xlabel(r"Root $a$",labelpad=8);ax.set_ylabel(r"Child $b_0$",labelpad=8);ax.set_zlabel(r"Child $b_1$",labelpad=7)
ax.set_xticks([.42,.46,.50,.54,.58]);ax.set_yticks([.21,.25,.29]);ax.set_zticks([.71,.75,.79])
ax.view_init(elev=24,azim=-53)
fig.text(.75,.79,"Two truths",fontsize=13,weight="bold")
fig.text(.75,.745,r"$\theta_1=(.46,.25,.75)$",fontsize=12,color="#1476A8")
fig.text(.75,.705,r"$\theta_2=(.54,.25,.75)$",fontsize=12,color="#B87516")
fig.text(.75,.62,"Common report face",fontsize=13,weight="bold",color="#23705C")
fig.text(.75,.578,r"$a=.50$",fontsize=12)
fig.text(.75,.537,r"$b_0\in[.21,.29]$",fontsize=12)
fig.text(.75,.496,r"$b_1\in[.71,.79]$",fontsize=12)
fig.text(.75,.414,"Every point of this face\nmeets both loss caps.",fontsize=11.2,color="#526273",linespacing=1.45)
fig.legend(handles=[Patch(facecolor="#1476A8",alpha=.2,edgecolor="#1476A8",label=r"$\theta_1$ loss ball"),Patch(facecolor="#D58A1F",alpha=.2,edgecolor="#D58A1F",label=r"$\theta_2$ loss ball"),Patch(facecolor="#5BA28B",alpha=.65,edgecolor="#23705C",label="Intersection")],loc="lower center",bbox_to_anchor=(.56,.13),ncol=3,frameon=False,fontsize=11)
fig.text(.06,.075,"The 16-profile score differences are at most 4δ; hence all rational mixtures admit a common table. The pair requires loss ≥ 0.04.",fontsize=10.1,color="#526273")
fig.text(.06,.04,"Exact geometry for this pair, not a universal description of the mixed-graph or randomized-report problem.",fontsize=10.1,color="#526273")
save(fig,"native-report-geometry")
print("Exact native pair compatibility and report-face bounds verified with rational arithmetic.")
