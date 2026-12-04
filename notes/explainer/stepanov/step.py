import numpy as np, sys, itertools, time
from math import comb
def isprime(n): return n>1 and all(n%q for q in range(2,int(n**.5)+1))
def nullvec(M,p):
    M=M.copy()%p; R,Cc=M.shape; piv=[]; r=0
    for c in range(Cc):
        if r==R: break
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        k=r+nz[0]; M[[r,k]]=M[[k,r]]
        inv=pow(int(M[r,c]),p-2,p); M[r]=(M[r]*inv)%p
        col=M[:,c].copy(); col[r]=0
        nzr=np.nonzero(col)[0]
        if len(nzr): M[nzr]=(M[nzr]-np.outer(col[nzr],M[r]))%p
        piv.append(c); r+=1
    free=[c for c in range(Cc) if c not in set(piv)]
    if not free: return None
    f=free[0]; v=np.zeros(Cc,dtype=np.int64); v[f]=1
    for i,c in enumerate(piv): v[c]=(-M[i,f])%p
    return v
def ff(n,k,p):
    r=1
    for j in range(k): r=r*(n-j)%p
    return r
def run(p,t,A,B,C,D):
    idx=[(a,b,c) for a in range(A) for b in range(B) for c in range(C)]
    rows=[]
    for d in range(D):
        blk=np.zeros((A+d,len(idx)),dtype=np.int64)
        for j,(a,b,c) in enumerate(idx):
            for i in range(d+1):
                co=comb(d,i)*ff(a+b*t,i,p)%p*ff(c*t,d-i,p)%p
                if co==0: continue
                for s in range(i+1):  # X^{a+d-i} * C(i,s) X^s
                    blk[a+d-i+s,j]=(blk[a+d-i+s,j]+co*comb(i,s))%p
        rows.append(blk)
    M=np.vstack(rows)
    v=nullvec(M,p)
    if v is None: return None
    deg=A-1+(B-1)*t+(C-1)*t
    psi=[0]*(deg+1)
    binc={}
    for j,(a,b,c) in enumerate(idx):
        lam=int(v[j])
        if not lam: continue
        n=c*t
        for s in range(n+1):
            psi[a+b*t+s]=(psi[a+b*t+s]+lam*comb(n,s))%p
    while psi and psi[-1]==0: psi.pop()
    return len(psi)-1, M.shape
def H_of(p,t):
    g=next(g for g in range(2,p) if all(pow(g,(p-1)//q,p)!=1 for q in set(f for f in range(2,p) if (p-1)%f==0 and isprime(f))))
    h=pow(g,(p-1)//t,p); return {pow(h,k,p) for k in range(t)}
if __name__=="__main__":
    p,t=int(sys.argv[1]),int(sys.argv[2])
    H=H_of(p,t); N=sum(1 for x in H if (x+1)%p in H)
    print("p",p,"t",t,"N",N)
    for D in map(int,sys.argv[3].split(',')):
        best=None
        for A in range(max(2,t//8),t+1,max(1,t//8)):
            for B in range(1,12):
                for C in range(1,12):
                    if A*B*C> sum(A+d for d in range(D)) and A*B*C<=1400:
                        deg=A-1+(B+C-2)*t
                        if best is None or deg<best[0]: best=(deg,A,B,C)
        if not best: print(D,"no params"); continue
        deg,A,B,C=best; t0=time.time()
        res=run(p,t,A,B,C,D)
        print("D",D,"A B C",A,B,C,"pred deg",deg,"actual deg",res and res[0],"bound N<=",res and res[0]//D,"matrix",res and res[1],"%.1fs"%(time.time()-t0))
