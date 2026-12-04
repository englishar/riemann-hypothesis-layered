import sys,time,json
from step import run,H_of,nullvec,ff
import numpy as np
from math import comb
p,t=7681,480
H=H_of(p,t); pts=sorted(x for x in H if (x+1)%p in H); N=len(pts)
def params(D,cap):
    best=None
    for A in range(1,t+1):
        for B in range(1,40):
            for C in range(1,40):
                n=A*B*C
                if n>cap: break
                if n> sum(A+d for d in range(D)):
                    deg=A-1+(B+C-2)*t
                    if best is None or deg<best[0]: best=(deg,A,B,C)
    return best
def run2(A,B,C,D):
    # returns psi coeffs
    idx=[(a,b,c) for a in range(A) for b in range(B) for c in range(C)]
    rows=[]
    for d in range(D):
        blk=np.zeros((A+d,len(idx)),dtype=np.int64)
        for j,(a,b,c) in enumerate(idx):
            for i in range(d+1):
                co=comb(d,i)*ff(a+b*t,i,p)%p*ff(c*t,d-i,p)%p
                if co==0: continue
                for s in range(i+1): blk[a+d-i+s,j]=(blk[a+d-i+s,j]+co*comb(i,s))%p
        rows.append(blk)
    M=np.vstack(rows); v=nullvec(M,p)
    deg=A-1+(B-1)*t+(C-1)*t; psi=[0]*(deg+1)
    for j,(a,b,c) in enumerate(idx):
        lam=int(v[j])
        if lam:
            for s in range(c*t+1): psi[a+b*t+s]=(psi[a+b*t+s]+lam*comb(c*t,s))%p
    while psi and psi[-1]==0: psi.pop()
    return psi,M.shape
def order_at(psi,x):
    k=0; q=psi[:]
    while True:
        # synthetic division by (X-x)
        r=0; out=[0]*(len(q)-1)
        for i in range(len(q)-1,-1,-1):
            r=(r*x+q[i])%p
            if i>0: out[i-1]=r
        if r!=0 or len(q)<=1: return k
        q=out; k+=1
res=[]
for D in [1,2,3,4,6,8,10,12,16,20,24,28,32]:
    pr=params(D,int(sys.argv[1]))
    if not pr: print(D,"none"); continue
    deg,A,B,C=pr; t0=time.time()
    psi,shape=run2(A,B,C,D)
    dg=len(psi)-1; ords=[order_at(psi,x) for x in pts]
    r=dict(D=D,A=A,B=B,C=C,deg=dg,bound=dg//D,rows=shape[0],cols=shape[1],minorder=min(ords),secs=round(time.time()-t0,1))
    print(json.dumps(r),flush=True); res.append(r)
json.dump(dict(p=p,t=t,N=N,rows=res),open('sweep.json','w'))
print("N",N)
