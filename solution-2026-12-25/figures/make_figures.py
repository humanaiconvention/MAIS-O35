"""Generate the O35 reader-facing figures from the published empirical CSV.
The ambiguity diagram is symbolic and illustrates a same-graph compatible pair.
The empirical panels plot every published condition, without fitted or invented values.
"""
import csv
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, FuncFormatter, LogFormatterMathtext
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "figures"
DATA = ROOT / "empirical" / "curves.csv"
rows = list(csv.DictReader(DATA.open()))
assert len(rows) == 330
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 11,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.labelcolor": "#283548", "xtick.color": "#283548",
    "ytick.color": "#283548", "text.color": "#152638",
    "svg.hashsalt": "MAIS-O35-2026-12-25", "svg.fonttype": "none",
    "figure.facecolor": "white", "axes.facecolor": "white"
})
BLUE, ORANGE, INK, MUTED = "#1D6598", "#B87516", "#152638", "#526273"

def save(fig, name):
    fig.savefig(OUT / f"{name}.png", dpi=180, facecolor="white",
                metadata={"Software": "Matplotlib", "Description": "MAIS-O35 research companion"})
    fig.savefig(OUT / f"{name}.svg", facecolor="white",
                metadata={"Date": None, "Creator": "MAIS-O35 research companion"})
    plt.close(fig)

# A symbolic proof illustration; horizontal locations are not model estimates.
fig, (ax, bx) = plt.subplots(1, 2, figsize=(12, 4.6), gridspec_kw={"width_ratios": [1, 1.05]})
fig.subplots_adjust(left=.055, right=.96, top=.75, bottom=.22, wspace=.36)
fig.text(.055,.94,"Why a shared legal response table creates an error floor",fontsize=18,weight="bold")
fig.text(.055,.885,"Same-graph pair  •  symbolic geometry, not measured data",fontsize=11,color=MUTED)
for a in (ax,bx):
    a.set_xlim(0,1); a.set_ylim(0,1); a.axis("off")
ax.set_title("1   What can the observer see?",loc="left",fontsize=13,weight="bold",pad=15)
# No numeric values are assigned to the schematic intervals.
ax.text(.07,.78,r"Model $\theta_1$",color=BLUE,weight="bold")
ax.text(.07,.49,r"Model $\theta_2$",color=ORANGE,weight="bold")
ax.hlines(.66,.13,.70,color=BLUE,lw=8)
ax.hlines(.37,.43,.94,color=ORANGE,lw=8)
ax.hlines([.66,.37],.43,.70,color="#427d72",lw=8)
ax.axvspan(.43,.70,ymin=.30,ymax=.71,color="#427d72",alpha=.12)
ax.plot([.56,.56],[.28,.79],ls="--",lw=1.5,color=INK)
ax.scatter([.56,.56],[.66,.37],s=50,c=INK,zorder=3)
ax.text(.56,.20,r"common legal mean $p(q)$",ha="center",fontsize=11)
ax.text(.50,.03,"If this intersection is nonempty for every\nquery, one full table is legal for both models.",ha="center",fontsize=10.4,color=MUTED)

bx.set_title("2   What must the observer report?",loc="left",fontsize=13,weight="bold",pad=15)
bx.hlines(.57,.14,.86,color="#8796A5",lw=1.6)
bx.scatter([.14,.86],[.57,.57],s=100,c=[BLUE,ORANGE],zorder=3)
bx.scatter([.50],[.57],s=85,c="#427d72",marker="D",zorder=3)
bx.text(.14,.67,r"$\theta_1$",ha="center",color=BLUE,fontsize=14)
bx.text(.86,.67,r"$\theta_2$",ha="center",color=ORANGE,fontsize=14)
bx.text(.5,.68,"midpoint",ha="center",color="#356b61",fontsize=10.5)
bx.annotate("",xy=(.86,.82),xytext=(.14,.82),arrowprops={"arrowstyle":"<->","color":INK,"lw":1.4})
bx.text(.5,.88,r"$d=\|\theta_1-\theta_2\|_\infty$",ha="center",fontsize=13)
for left,right in [(.14,.50),(.50,.86)]:
    bx.annotate("",xy=(right,.42),xytext=(left,.42),arrowprops={"arrowstyle":"<->","color":MUTED,"lw":1.3})
    bx.text((left+right)/2,.32,r"$d/2$",ha="center",fontsize=13)
bx.text(.5,.06,"Identical transcript laws imply the same report law.\nThe worst expected loss is at least $d/2$.",ha="center",fontsize=10.4,color=MUTED)
fig.text(.055,.09,"The midpoint attains the pair bound. The full theorem takes the supremum over compatible fibers and also handles mixed graphs.",fontsize=10.2,color=MUTED)
save(fig, "ambiguity-floor")

# Exact empirical curves, one family per sheet so every tested condition is visible.
palette = ["#26374B","#0072B2","#009E73","#D55E00","#9D5AA3","#B08016"]
markers = ["o","s","^","D","v","P"]
noises = [0.0,.05,.2]
metrics = [("median","Median recovery error (log scale)"),("p95","95th-percentile error (log scale)")]
all_caps = [2**n for n in range(4,15)]
def empirical(family, values, title, subtitle, name):
    series = [("optimal",0.0,"Optimal (δ = 0)")]+[(family,v,
        (f"δ = {v:g}" if family=="adversarial" else f"β = {v:g}")) for v in values]
    fig, axes=plt.subplots(2,3,figsize=(12.8,7.7),sharex=True,sharey=True)
    fig.subplots_adjust(left=.105,right=.98,top=.79,bottom=.17,hspace=.29,wspace=.14)
    fig.text(.105,.956,title,fontsize=19,weight="bold")
    fig.text(.105,.909,subtitle,fontsize=11,color=MUTED)
    handles=[]
    for j,noise in enumerate(noises):
        for i,(metric,label) in enumerate(metrics):
            ax=axes[i,j]
            for k,(f,v,desc) in enumerate(series):
                subset=sorted([r for r in rows if r["family"]==f and
                    float(r["value"])==v and float(r["noise"])==noise],key=lambda r:int(r["N"]))
                assert [int(r["N"]) for r in subset]==all_caps
                val=[float(r[metric]) for r in subset]
                assert all(0<y<=1 for y in val)
                line,=ax.plot(all_caps,val,marker=markers[k],markersize=3.7,
                      lw=1.7,color=palette[k],label=desc,alpha=.94,
                      linestyle="--" if k==0 else "-")
                if i==0 and j==0: handles.append(line)
            ax.set_xscale("log",base=2)
            ax.set_yscale("log")
            ax.set_ylim(1e-13,1.6);ax.set_xlim(14,19000)
            ax.grid(axis="y",alpha=.18,color="#64748B")
            ax.xaxis.set_major_locator(FixedLocator([16,64,256,1024,4096,16384]))
            ax.xaxis.set_major_formatter(FuncFormatter(lambda x,_:f"{int(x):,}"))
            ax.yaxis.set_major_locator(FixedLocator([10.0**(-e) for e in range(0,13,2)]))
            ax.yaxis.set_major_formatter(LogFormatterMathtext(base=10))
            if i==0: ax.set_title(f"{noise:.0%} independent flips",fontsize=12,weight="bold",pad=8)
            if j==0: ax.set_ylabel(label,fontsize=10.9)
            if i==1: ax.set_xlabel("Read cap (log₂ scale)",fontsize=10.5)
    fig.legend(handles=handles,loc="upper center",bbox_to_anchor=(.54,.865),
               ncol=len(handles),frameon=False,columnspacing=1.4,handlelength=2.2,fontsize=10)
    fig.text(.105,.085,"1,000 sampled models per condition  •  11 deterministic read caps  •  fixed public utility and simulation seed",
             color=MUTED,fontsize=10.2)
    fig.text(.105,.04,"Observed quantiles, not minimax bounds. Error = 1 for wrong graph; otherwise max CPT error. Noiseless plateau is numerical.",
             color=MUTED,fontsize=10.1)
    save(fig,name)
empirical("adversarial",[.0001,.001,.01,.05],
    "Recovery with regret-bounded responses",
    "Optimal baseline and all four regret levels; legal mean closest to 1/2 (not worst-case minimax).",
    "empirical-regret")
empirical("Boltzmann",[1,4,16,64,256],
    "Recovery with Boltzmann responses",
    "Optimal baseline and all five inverse-temperature levels; identical sampled model population.",
    "empirical-boltzmann")
