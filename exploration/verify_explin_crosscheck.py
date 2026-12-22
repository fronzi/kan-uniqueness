#!/usr/bin/env python3
"""
verify_explin_crosscheck.py -- second, separately written set of exact checks of the appendix on exponential plus linear outer functions (n = 3, m = 2):
Lemmas POLE-1, POLE-2, ZW, CAFF, B-a, B-b, MIX, plus end-to-end checks and a randomized exact search.

It shares no code with the other verify_explin_*.py scripts.  All Groebner bases are over Q (sympy), with nondegeneracy imposed by Rabinowitsch
saturation 1 - T*prod(nonzero).  "EXACT" = exact rational/symbolic computation; "FLOAT" = mpmath
floating point, evidence only.

Run:  python3 exploration/verify_explin_crosscheck.py > exploration/verify_explin_crosscheck.log 2>&1
(about 300 s; section A3 alone: exploration/verify_explin_crosscheck_A3.py)
"""
import sys, time, random, platform, datetime, itertools
import sympy as sp, mpmath as mp
from fractions import Fraction as Fr
from sympy import symbols, Poly, groebner, factor_list, Rational as R
SEED=20261212
try:
    import flint; FLINT=flint.__version__
except Exception: FLINT='not installed'
print("verify_explin_crosscheck.py")
print("command : python3 " + " ".join(sys.argv))
print(f"date    : {datetime.datetime.now().isoformat(timespec='seconds')}")
print(f"python  : {platform.python_version()}  sympy {sp.__version__}  mpmath {mp.__version__}  python-flint {FLINT} (not used)")
print(f"seed    : {SEED} (random.Random(SEED) for search instances; SEED+7 B-a cubic instances; SEED+11 gauge elements)")
print("scope   : appendix on exponential plus linear outer functions (n = 3, m = 2)")
import sympy as sp, itertools, time
from fractions import Fraction as Fr
from sympy import symbols, Poly, expand, groebner, factor_list
x=symbols('x'); XV=symbols('X1:4')
TS=symbols('T_sat')
LOGT={'E','E2','CO'}          # node types carrying a log term d*log(mode)
PATT={'E','E2'}               # patterned types requiring d != 0 (roots of mode pinned by residues)
def div_of(expr):
    num,den=sp.fraction(sp.together(sp.sympify(expr)))
    d={}
    for part,sgn in ((num,1),(den,-1)):
        part=sp.expand(part)
        if part.free_symbols==set(): continue
        _,fl=factor_list(part,x)
        for f,m in fl:
            fm=Poly(f,x).monic().as_expr(); d[fm]=d.get(fm,0)+sgn*m
    return {k:v for k,v in d.items() if v!=0}
def dg(f): return Poly(f,x).degree()
def products(atoms,maxdeg):
    out=[]
    def rec(i,cur,d):
        if i==len(atoms): out.append(dict(cur)); return
        f,df=atoms[i]; m=0
        while d+m*df<=maxdeg:
            if m: cur[f]=m
            rec(i+1,cur,d+m*df); m+=1
        cur.pop(f,None)
    rec(0,{},0); return out
def rref(rows,nv):
    """rows: list of tuples of Fractions length nv+1 -> canonical RREF tuple or None if inconsistent"""
    M=[list(r) for r in rows]; piv=[]; r=0
    for c in range(nv):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; pv=M[r][c]; M[r]=[v/pv for v in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
    for i in range(r,len(M)):
        if M[i][nv]!=0: return None
    return tuple(tuple(M[i]) for i in range(r))
class Inst:
    def __init__(s,name,model,Y,W,C1,C2,a,b,allow_zero_d=False):
        s.name,s.model=name,model
        s.Y=[sp.nsimplify(y) for y in Y]; s.W=[sp.nsimplify(w) for w in W]
        s.C1,s.C2=sp.nsimplify(C1),sp.nsimplify(C2); s.a,s.b=Fr(str(a)),Fr(str(b))
        s.dY=[div_of(y) for y in s.Y]; s.dW=[div_of(w) for w in s.W]
        s.known=[]
        for i in range(3):
            ks=set(s.dY[i])|set(s.dW[i])
            if model=='laurent': ks.add(x)
            s.known.append(sorted(ks,key=str))
        s.allow_zero_d=allow_zero_d
def patterns(inst,typ,i,xis):
    known=inst.known[i]
    if typ=='E':
        atoms=[(f,dg(f)) for f in known]+[(x-xi,1) for xi in xis]
        res=[]
        for N in products(atoms,2):
            ld=dict(N)
            if inst.model=='laurent': ld[x]=ld.get(x,0)-1
            res.append((('E',tuple(sorted(N.items(),key=str))),{k:v for k,v in ld.items() if v}))
        return res
    if typ=='E2':
        res=[(('E2',()),{})]
        for f in known:
            if dg(f)==1: res.append((('E2',((f,1),)),{f:1}))
        for xi in xis: res.append((('E2',((x-xi,1),)),{x-xi:1}))
        return res
    if typ=='CO':
        return [(('CO',e),({x:e} if e else {})) for e in (-1,0,1)]
    return [((typ,None),{})]
def input_options(inst,t1,t2,i):
    xis=symbols(f'xi{i+1}_1 xi{i+1}_2')
    opts={}
    P1=patterns(inst,t1,i,xis); P2=patterns(inst,t2,i,xis)
    if getattr(inst,'fix1',None): P1=[p for p in P1 if p[0]==inst.fix1[i]]
    for (p1,l1),(p2,l2) in itertools.product(P1,P2):
        used=set(k for k in list(l1)+list(l2) if k.free_symbols & set(xis))
        # canonical use of extras: xi_2 only with xi_1
        u1=any(xis[0] in k.free_symbols for k in used); u2=any(xis[1] in k.free_symbols for k in used)
        if u2 and not u1: continue
        pts=set(inst.known[i])|set(l1)|set(l2)
        rows=[]
        if 'AFF' in (t1,t2):
            opts.setdefault((),[]).append((p1,p2,[xi for xi,u in zip(xis,(u1,u2)) if u])); continue
        for p in pts:
            rhs=inst.a*inst.dY[i].get(p,0)+inst.b*inst.dW[i].get(p,0)
            m1=Fr(l1.get(p,0)) if t1 in LOGT else Fr(0)
            m2=Fr(l2.get(p,0)) if t2 in LOGT else Fr(0)
            if t1 not in LOGT and t2 not in LOGT:
                if rhs!=0: rows=None; break
                continue
            rows.append((m1,m2,rhs))
        if rows is None: continue
        # non-log nodes: force d=0
        if t1 not in LOGT: rows.append((Fr(1),Fr(0),Fr(0)))
        if t2 not in LOGT: rows.append((Fr(0),Fr(1),Fr(0)))
        R=rref(rows,2)
        if R is None: continue
        opts.setdefault(R,[]).append((p1,p2,[xi for xi,u in zip(xis,(u1,u2)) if u]))
    return opts
def d_ok(R,inst,t1,t2):
    """R = rref of combined system; check exists solution with d_j!=0 for patterned types"""
    if inst.allow_zero_d or R==(): return True
    need=[k for k,t in enumerate((t1,t2)) if t in PATT]
    if not need: return True
    # solution set: pivots fix values; free vars arbitrary
    fixed={}
    piv=[]
    for row in R:
        c=next(j for j in range(2) if row[j]!=0); piv.append(c)
        others=[j for j in range(2) if j!=c and row[j]!=0]
        if not others: fixed[c]=row[2]
        else: fixed[c]=None  # depends on free var
    for k in need:
        if k in fixed and fixed[k] is not None and fixed[k]==0: return False
    return True
def tensor_and_unknowns(inst,typ,pats,tag):
    """returns (tensor expr in X1..X3, onevar pieces per input (Q only), unknowns, nonzero list, mode functions per input)"""
    unk=[]; nz=[]; modes=[]
    L=inst.model=='laurent'
    if typ=='E':
        DD=symbols(f'DD{tag}'); unk.append(DD); nz.append(DD)
        fs=[]
        for i,(p,_) in enumerate(pats):
            N=sp.Mul(*[f**m for f,m in p[1]]) if p[1] else sp.Integer(1)
            A=N/x if L else N
            fs.append(A); modes.append(A)
        ten=DD*sp.Mul(*[fs[i].subs(x,XV[i]) for i in range(3)])
        return ten,[0,0,0],unk,nz,modes
    if typ=='E2':
        DD,DP=symbols(f'DD{tag} DP{tag}'); unk+= [DD,DP]; nz+=[DD,DP]
        gs=[]
        for i,(p,_) in enumerate(pats):
            g=sp.Mul(*[f**m for f,m in p[1]]) if p[1] else sp.Integer(1); gs.append(g); modes.append(g)
        ten=DD*sp.Mul(*[gs[i].subs(x,XV[i]) for i in range(3)])+DP*sp.Mul(*[(gs[i]**2).subs(x,XV[i]) for i in range(3)])
        return ten,[0,0,0],unk,nz,modes
    if typ=='CO':
        DD,DP=symbols(f'DD{tag} DP{tag}'); unk+=[DD,DP]; nz+=[DD,DP]
        gs=[x**p[1] for (p,_) in pats]; modes=gs
        ten=DD*sp.Mul(*[gs[i].subs(x,XV[i]) for i in range(3)])+DP*sp.Mul(*[(1/gs[i]).subs(x,XV[i]) for i in range(3)])
        return ten,[0,0,0],unk,nz,modes
    if typ=='E0':
        al=symbols(f'al{tag}_0:9'); unk+=list(al)
        As=[(al[3*i]+al[3*i+1]*x+al[3*i+2]*x**2)/(x if L else 1) for i in range(3)]; modes=As
        ten=sp.Mul(*[As[i].subs(x,XV[i]) for i in range(3)])
        return ten,[0,0,0],unk,nz,modes
    if typ=='E20':
        pq=symbols(f'g{tag}_0:6'); DP=symbols(f'DP{tag}'); unk+=list(pq)+[DP]; nz.append(DP)
        gs=[pq[2*i]+pq[2*i+1]*x for i in range(3)]; modes=gs
        ten=sp.Mul(*[gs[i].subs(x,XV[i]) for i in range(3)])+DP*sp.Mul(*[(gs[i]**2).subs(x,XV[i]) for i in range(3)])
        return ten,[0,0,0],unk,nz,modes
    if typ=='Q':
        pq=symbols(f'q{tag}_0:6'); e,f=symbols(f'e{tag} f{tag}'); unk+=list(pq)+[e,f]; nz.append(e)
        ps=[pq[2*i]+pq[2*i+1]*x for i in range(3)]; modes=ps
        ten=2*e*(ps[0].subs(x,XV[0])*ps[1].subs(x,XV[1])+ps[0].subs(x,XV[0])*ps[2].subs(x,XV[2])+ps[1].subs(x,XV[1])*ps[2].subs(x,XV[2]))
        one=[e*ps[i]**2+f*ps[i] for i in range(3)]
        return ten,one,unk,nz,modes
    if typ=='AFF':
        return sp.Integer(0),[0,0,0],[],[],[None,None,None]
def poly_system(inst,t1,t2,pats1,pats2,xis_used):
    ten1,one1,u1,nz1,m1=tensor_and_unknowns(inst,t1,pats1,'a')
    ten2,one2,u2,nz2,m2=tensor_and_unknowns(inst,t2,pats2,'b')
    Th=inst.C1*sp.Mul(*[inst.Y[i].subs(x,XV[i]) for i in range(3)])+inst.C2*sp.Mul(*[inst.W[i].subs(x,XV[i]) for i in range(3)])
    Pi=Th-ten1-ten2
    sh=1 if inst.model=='laurent' else 0
    num=sp.expand(Pi*(XV[0]*XV[1]*XV[2])**sh)
    P=Poly(num,*XV)
    eqs=[]; onev={0:{},1:{},2:{}}
    for mon,cf in P.terms():
        nzs=[k for k in range(3) if mon[k]!=sh]
        if len(nzs)>=2: eqs.append(cf)
        elif len(nzs)==1: onev[nzs[0]][mon[nzs[0]]-sh]=onev[nzs[0]].get(mon[nzs[0]]-sh,0)+cf
    if 'AFF' not in (t1,t2):
        for i in range(3):
            q=sp.expand(one1[i]+one2[i])
            qd={}
            if q!=0:
                for (ex,),cf in Poly(q,x).terms(): qd[ex]=cf
            for ex in set(onev[i])|set(qd):
                if ex!=0: eqs.append(onev[i].get(ex,0)-qd.get(ex,0))
    unk=u1+u2+list(xis_used); nz=nz1+nz2
    for xi in xis_used:
        i=int(str(xi)[2])-1
        for f in inst.known[i]: nz.append(f.subs(x,xi))
    xs_by_input={}
    for xi in xis_used: xs_by_input.setdefault(str(xi)[2],[]).append(xi)
    for v in xs_by_input.values():
        if len(v)==2: nz.append(v[0]-v[1])
    eqs=[sp.expand(e) for e in eqs if sp.expand(e)!=0]
    return eqs,unk,nz,(m1,m2)
def solve_combo(eqs,unk,nz):
    if any(e.free_symbols==set() for e in eqs): return [sp.Integer(1)]
    if not unk: return [sp.Integer(1)] if eqs else []
    G=groebner(eqs+[1-TS*sp.Mul(*nz)] if nz else eqs,*(unk+[TS]),order='grevlex')
    return list(G.exprs)
def run_instance(inst,pairs,log,verbose=False,maxcombos=None):
    found=[]; stats={}
    for (t1,t2) in pairs:
        t0=time.time()
        opts=[input_options(inst,t1,t2,i) for i in range(3)]
        ncomb=0; nsys=0; nsol=0
        keys=[list(o.keys()) for o in opts]
        for R0,R1,R2 in itertools.product(*keys):
            rows=list(R0)+list(R1)+list(R2)
            R=rref(rows,2) if rows else ()
            if 'AFF' in (t1,t2): R=()
            if R is None or not d_ok(R,inst,t1,t2): continue
            for c0,c1,c2 in itertools.product(opts[0][R0],opts[1][R1],opts[2][R2]):
                ncomb+=1
                pats1=[(c[0],None) for c in (c0,c1,c2)]; pats2=[(c[1],None) for c in (c0,c1,c2)]
                xis_used=c0[2]+c1[2]+c2[2]
                eqs,unk,nz,modes=poly_system(inst,t1,t2,pats1,pats2,xis_used)
                nsys+=1
                G=solve_combo(eqs,unk,nz)
                if G!=[1] and G!=[sp.Integer(1)]:
                    nsol+=1; found.append((t1,t2,[c0,c1,c2],R,G,modes))
        stats[(t1,t2)]=(ncomb,nsol,time.time()-t0)
    return found,stats
# ============================ helpers ============================
RESULTS=[]
def check(name, ok, detail='', kind='EXACT'):
    RESULTS.append((name, bool(ok), kind))
    print(f"[{'PASS' if ok else 'FAIL'}] [{kind}] {name}" + (f" :: {detail}" if detail else ''), flush=True)
def sat_gb(eqs, nz, vars_):
    eqs=[sp.expand(e) for e in eqs if sp.expand(e)!=0]
    extra=[1-TS*sp.Mul(*nz)] if nz else []
    return groebner(eqs+extra, *(list(vars_)+([TS] if nz else [])), order='grevlex')
def in_radical(eqs, nz, vars_, f):
    z=symbols('z_rab')
    G=groebner([sp.expand(e) for e in eqs]+([1-TS*sp.Mul(*nz)] if nz else [])+[1-z*f], *(list(vars_)+([TS] if nz else [])+[z]), order='grevlex')
    return list(G.exprs)==[1]
def is_one(G): return list(G.exprs)==[1]
def in_ideal(G, f): return G.reduce(sp.expand(f))[1]==0
def components(P, gens, slotof):
    P=Poly(sp.expand(P), *gens); multi=[]; one={}
    for mon,cf in P.terms():
        sl=sorted(set(slotof[i] for i,ex in enumerate(mon) if ex>0))
        if len(sl)>=2: multi.append(cf)
        elif len(sl)==1: one[mon]=(sl[0],cf)
    return multi, one

# ============================ A. exact algebra ============================
def sectionA1_SL():
    print("\n--- A1. SL: diagonal 2x2x2 tensor, rank 2 and uniqueness of the two-term decomposition ---")
    a=symbols('a1 a2'); b=symbols('b1 b2'); c=symbols('c1 c2'); p=symbols('p1 p2'); q=symbols('q1 q2'); r=symbols('r1 r2')
    C1,C2=symbols('C1 C2')
    def Tt(i,j,k): return C1*int(i==0 and j==0 and k==0)+C2*int(i==1 and j==1 and k==1)
    eq2=[a[i]*b[j]*c[k]+p[i]*q[j]*r[k]-Tt(i,j,k) for i in range(2) for j in range(2) for k in range(2)]
    eq1=[a[i]*b[j]*c[k]-Tt(i,j,k) for i in range(2) for j in range(2) for k in range(2)]
    V=list(a)+list(b)+list(c)+list(p)+list(q)+list(r)+[C1,C2]
    check("SL rank<=1 impossible (GB of a(x)b(x)c = C1 e111 + C2 e222, C1C2!=0, is [1])", is_one(sat_gb(eq1,[C1,C2],list(a)+list(b)+list(c)+[C1,C2])))
    ok=True
    for (u,v) in ((a,p),(b,q),(c,r)):
        for f in (u[1]*u[0], u[1]*v[1], v[0]*u[0], v[0]*v[1]):
            ok&=in_radical(eq2,[C1,C2],V,f)
    check("SL two-term decompositions: each factor pair is (e1,e2) or (e2,e1) in every slot (products in radical, Rabinowitsch)", ok)
    # consistency across slots: first term is e1-type in slot 1 iff in slots 2,3: a2*b1, a2*c1 in radical etc.
    ok=all(in_radical(eq2,[C1,C2],V,f) for f in (a[1]*b[0], a[0]*b[1], a[1]*c[0], a[0]*c[1]))
    check("SL: the pairing is the same in all three slots", ok)
    x_,y_=symbols('x_ y_')
    e1=sp.Matrix([1,0]); e2=sp.Matrix([0,1]); f_=sp.Matrix([0,1]); e_=sp.Matrix([1,0])
    d1=sp.factor((x_*e1*e1.T+y_*e2*e2.T).det()); d2=sp.factor((x_*e_*e_.T+y_*(f_*e_.T+e_*f_.T)).det())
    check("slice space <e1e1^T,e2e2^T>: det = x*y (rank-one elements are multiples of e1e1^T or e2e2^T)", sp.simplify(d1-x_*y_)==0, str(d1))
    check("slice space <ee^T, fe^T+ef^T> (type <1,e,te>): det = -y^2 (rank-one elements are multiples of ee^T)", sp.simplify(d2+y_**2)==0, str(d2))
    # slices of A2 e^3 + B2 (f e e + e f e + e e f): contract slot 3 with (alpha,beta)
    A2,B2,al,be=symbols('A2 B2 al be')
    import itertools as it
    def ten(i,j,k):
        idx=(i,j,k); ne=idx.count(0); nf=idx.count(1)
        return A2*int(ne==3)+B2*int(ne==2 and nf==1)
    S=sp.Matrix(2,2,lambda i,j: al*ten(i,j,0)+be*ten(i,j,1))
    target=sp.Matrix([[al*A2+be*B2, al*B2],[al*B2,0]])
    check("type <1,e,te>: slot slices of A2 e^3 + B2 sym(f e e) lie in <ee^T, fe^T+ef^T>", sp.simplify(S-target)==sp.zeros(2,2))

def mix_system(case):
    Y1,W1,Y2,Y3=symbols('Y1 W1 Y2 Y3'); C1,C2,k2,c2,k3,c3,D1,D2=symbols('C1 C2 k2 c2 k3 c3 D1 D2')
    if case=='i':
        W2s=symbols('W2'); e=symbols('e11 e12 e21 e22'); u=symbols('u11 u12 u21 u22'); v=symbols('v11 v12 v21 v22')
        W3=k3*Y3+c3
        A=lambda j,s,Ys,Ws: e[2*(j-1)+s-1]+u[2*(j-1)+s-1]*Ys+v[2*(j-1)+s-1]*Ws
        P=C1*Y1*Y2*Y3+C2*W1*W2s*W3-D1*A(1,1,Y1,W1)*A(1,2,Y2,W2s)*Y3-D2*A(2,1,Y1,W1)*A(2,2,Y2,W2s)*W3
        gens=(Y1,W1,Y2,W2s,Y3); slotof=[1,1,2,2,3]
        unk=list(e)+list(u)+list(v)+[D1,D2]; par=[C1,C2,k3,c3]
        concl=list(e)+[v[0],v[1],u[2],u[3]]
        dl_inputs=(3,)
    else:
        e1,u1,v1,e2,u2,v2=symbols('e1 u1 v1 e2 u2 v2')
        W2=k2*Y2+c2; W3=k3*Y3+c3
        A11=e1+u1*Y1+v1*W1; A21=e2+u2*Y1+v2*W1
        if case=='ii': P=C1*Y1*Y2*Y3+C2*W1*W2*W3-D1*A11*Y2*Y3-D2*A21*W2*W3
        else: P=C1*Y1*Y2*Y3+C2*W1*W2*W3-D1*A11*Y2*W3-D2*A21*W2*Y3
        gens=(Y1,W1,Y2,Y3); slotof=[1,1,2,3]
        unk=[e1,u1,v1,e2,u2,v2,D1,D2]; par=[C1,C2,k2,c2,k3,c3]
        concl=[e1,e2,v1,u2]
        dl_inputs=(2,3)
    multi,one=components(P,gens,slotof)
    delta=[cf for mon,(s,cf) in one.items() if s in dl_inputs]
    return multi,delta,unk,par,concl,(C1,C2,k2,c2,k3,c3,D1,D2)

def sectionA3_MIX():
    print("\n--- A3. MIX: tensor identities with POLE-1 pairings; parameters k_s,c_s,C_q as variables (saturated) and specialised ---")
    for case in ('i','ii','iii'):
        multi,delta,unk,par,concl,(C1,C2,k2,c2,k3,c3,D1,D2)=mix_system(case)
        nz=par+[D1,D2]
        G0=sat_gb(multi,nz,unk+par); G1=sat_gb(multi+delta,nz,unk+par)
        if case=='i':
            check("MIX(i) generic (k3,c3,C1,C2 variables, all !=0): eps=0, Abar_1 || Y, Abar_2 || W on inputs 1,2 lie in the ideal (no delta condition used)", all(in_ideal(G0,f) for f in concl), f"GB size {len(G0.exprs)}")
        elif case=='ii':
            check("MIX(ii) generic WITHOUT the delta_s=const condition: conclusion NOT forced (one-parameter family)", not all(in_radical(multi,nz,unk+par,f) for f in concl))
            # exhibit the family member
            fam=[g for g in G0.exprs if g.has(symbols('e1')) and g.has(symbols('e2')) and sp.Poly(g,*unk).total_degree()<=2]
            check("MIX(ii) generic WITH delta_2, delta_3 constant: eps_{1,1}=eps_{2,1}=0, v1=0, u2=0 in the ideal (affine node)", all(in_ideal(G1,f) for f in concl))
        else:
            check("MIX(iii) mixed pairing, generic, no delta condition: Groebner basis [1] (contradiction)", is_one(G0))
        # specialised values
        specs=[(1,1,1,1,1,1),(1,-1,-1,1,1,-1),(2,sp.Rational(1,2),sp.Rational(1,2),2,1,-1),(1,1,2,3,1,-sp.Rational(1,2)),
               (1,1,2,3,1,sp.Rational(1,2)),(-1,-1,-1,-1,1,1),(3,-2,-sp.Rational(1,3),5,-2,7),(1,1,1,1,1,-1),(-2,3,sp.Rational(1,2),-1,4,1)]
        allok=True; bad=[]
        for (K2,Cc2,K3,Cc3,CC1,CC2) in specs:
            sub={k2:K2,c2:Cc2,k3:K3,c3:Cc3,C1:CC1,C2:CC2}
            m=[sp.expand(f.subs(sub)) for f in multi]; d=[sp.expand(f.subs(sub)) for f in delta]
            if case=='i': G=sat_gb(m,[D1,D2],unk); ok=all(in_ideal(G,f) for f in concl)
            elif case=='ii':
                G=sat_gb(m+d,[D1,D2],unk); ok=all(in_ideal(G,f) for f in concl)
            else: G=sat_gb(m,[D1,D2],unk); ok=is_one(G)
            if not ok: allok=False; bad.append(sub)
        check(f"MIX({case}) at {len(specs)} specialised rational (k2,c2,k3,c3,C1,C2) incl. k2k3=1, C2=+-C1/(k2k3), C1=-C2: same conclusion", allok, f"failures: {bad}" if bad else '')

def sectionA4_CAFF():
    print("\n--- A4. CAFF: cosh/trig shapes, vanishing of 2-slot coefficients sigma_p^{+-1} sigma_q^{+-1} sigma_r^0 ---")
    sg=symbols('sg1:4'); r=symbols('r1:4'); C1,C2=symbols('C1 C2')
    def shape(i,s):
        S,R_=sg[s],r[s]
        return [S-R_, 1-R_/S, S-2*R_+R_**2/S][i]
    pats=[(i,j) for i in range(3) for j in range(3) if i!=j]
    nfail=0; n=0
    import itertools as it
    for combo in it.product(pats,repeat=3):
        Yp=sp.Mul(*[shape(combo[s][0],s) for s in range(3)]); Wp=sp.Mul(*[shape(combo[s][1],s) for s in range(3)])
        P=sp.expand((C1*Yp+C2*Wp)*sg[0]*sg[1]*sg[2])
        Pp=Poly(P,*sg); eqs=[]
        for mon,cf in Pp.terms():
            ex=[m-1 for m in mon]
            if ex.count(0)==1: eqs.append(cf)
        G=sat_gb(eqs,[r[0],r[1],r[2],C1,C2],[r[0],r[1],r[2],C1,C2]); n+=1
        if not is_one(G): nfail+=1; print("   non-[1] pattern:",combo,G.exprs)
    check(f"CAFF: all {n} ordered distinct-shape patterns (Y_s,W_s) give Groebner basis [1] (r_s,C_q variables, nonzero)", nfail==0)
    # specialised r values (incl. r1=r2=r3, r=1, r=-1) with C1/C2 free
    nfail=0; n=0
    for rv in [(1,1,1),(-1,-1,-1),(1,-1,2),(sp.Rational(1,2),sp.Rational(1,2),3),(2,2,-sp.Rational(1,3))]:
        for combo in it.product(pats,repeat=3):
            sub={r[s]:rv[s] for s in range(3)}
            Yp=sp.Mul(*[shape(combo[s][0],s) for s in range(3)]).subs(sub); Wp=sp.Mul(*[shape(combo[s][1],s) for s in range(3)]).subs(sub)
            Pp=Poly(sp.expand((C1*Yp+C2*Wp)*sg[0]*sg[1]*sg[2]),*sg)
            eqs=[cf for mon,cf in Pp.terms() if [m-1 for m in mon].count(0)==1]
            G=sat_gb(eqs,[C1,C2],[C1,C2]); n+=1
            if not is_one(G): nfail+=1
    check(f"CAFF at specialised roots (5 root triples x 216 patterns = {n}): all [1]", nfail==0)
    # the three coefficient vectors (sigma^1, sigma^-1) pairwise non-parallel and nonzero constant terms
    R_=symbols('R_',nonzero=True); sh=[sg[0]-R_,1-R_/sg[0],sg[0]-2*R_+R_**2/sg[0]]
    vecs=[(sp.expand(s).coeff(sg[0],1), sp.expand(s*sg[0]).coeff(sg[0],0)) for s in sh]
    consts=[sp.expand(s*sg[0]).coeff(sg[0],1) for s in sh]
    ok=all(sp.simplify(c)!=0 for c in consts) and all(sp.simplify(vecs[i][0]*vecs[j][1]-vecs[i][1]*vecs[j][0])!=0 for i in range(3) for j in range(i+1,3))
    check("CAFF shapes: nonzero constant coefficients and pairwise non-parallel (sigma, 1/sigma) coefficient vectors", ok, f"vectors {vecs}")

def sectionA5_ZW():
    print("\n--- A5. ZW: rational-ratio types <1, s^p, s^q>: which supports admit two distinct single-root windows ---")
    from math import gcd
    found=set(); wins={}
    for p in range(-12,13):
        for q in range(-12,13):
            if p==0 or q==0 or p==q or gcd(abs(p),abs(q))!=1: continue
            S={0,p,q}; W=[]
            for k in range(-13,13):
                for m in range(1,4):
                    if set(range(k,k+m+1))<=S: W.append((k,m))
            if len(W)>=2: found.add(tuple(sorted(S))); wins[tuple(sorted(S))]=W
    check("ZW: |p|,|q|<=12 coprime: only supports {0,1,2}, {-1,0,1}, {-2,-1,0} admit two distinct windows (exp2 / cosh-trig / reflected exp2)",
          found=={(0,1,2),(-1,0,1),(-2,-1,0)}, f"found {sorted(found)}; windows {wins}")
    check("ZW shape lists: {0,1,2} -> s-r, s(s-r), (s-r)^2 ; {-1,0,1} -> s-r, 1-r/s, (s-r)^2/s",
          sorted(wins[(0,1,2)])==[(0,1),(0,2),(1,1)] and sorted(wins[(-1,0,1)])==[(-1,1),(-1,2),(0,1)])

def sectionA6_Bb():
    print("\n--- A6. B-b algebra ---")
    s,y0,w0,l,lp,r=symbols('s y0 w0 l lp r')
    disc=sp.discriminant(w0+lp*s**2,s)
    check("B-b exp2: W = w0 + l' s^2 has discriminant -4 l' w0 (two distinct roots iff w0 != 0), Y = y0 + l s has <= 1 root", sp.simplify(disc+4*lp*w0)==0)
    sl,ll=symbols('sl ll',positive=True)
    expr=sp.expand_log(sp.log(lp*sl**2)-2*sp.log(ll*sl),force=True)
    check("B-b exp2 with y0=w0=0: log W - 2 log Y is constant (violates (A4))", sp.diff(expr,sl)==0)
    A_,B_,C_=symbols('A B C'); g=A_+B_*s+C_/s; g2=sp.expand(g**2)
    check("B-b cosh: (A + B s + C/s)^2 has s^2 and s^-2 coefficients B^2, C^2", g2.coeff(s,2)==B_**2 and sp.expand(g2*s**2).coeff(s,0)==C_**2)

def sectionA7_Bacubic():
    print("\n--- A7. B-a cubic type <1,t,t^2> ---")
    t=symbols('t1:4')
    y0=symbols('y0_1:4'); uu=symbols('u1:4'); vv=symbols('v1:4'); w0=symbols('w0_1:4'); om=symbols('om1:4'); A0=symbols('A0_1:4'); th=symbols('th1:4')
    c,e2,C1,C2,D1=symbols('c e2 C1 C2 D1'); S=t[0]+t[1]+t[2]
    V=list(y0)+list(uu)+list(vv)+list(w0)+list(om)+list(A0)+list(th)+[c,e2,C1,C2,D1]
    # pairing 1: Abar || Ybar, Wbar || tbar ; pairing 2: Abar || Wbar, Ybar || tbar  (Wbar general)
    Y=[y0[i]+uu[i]*t[i]+vv[i]*t[i]**2 for i in range(3)]; Wl=[w0[i]+om[i]*t[i] for i in range(3)]
    A=[A0[i]+th[i]*(uu[i]*t[i]+vv[i]*t[i]**2) for i in range(3)]
    t0=time.time()
    P=C1*Y[0]*Y[1]*Y[2]+C2*Wl[0]*Wl[1]*Wl[2]-D1*A[0]*A[1]*A[2]-c*S**3-e2*S**2
    multi,_=components(P,t,[1,2,3])
    G=sat_gb(multi,list(vv)+list(om)+[C1,C2,D1],V)
    check("B-a cubic, pairing (Abar||Ybar, Wbar||tbar), symbolic, (Ybar,Wbar) basis: full multi-slot system has GB [1]", is_one(G), f"{time.time()-t0:.1f}s")
    t0=time.time()
    P2=C2*Y[0]*Y[1]*Y[2]+C1*Wl[0]*Wl[1]*Wl[2]-D1*A[0]*A[1]*A[2]-c*S**3-e2*S**2
    multi2,_=components(P2,t,[1,2,3])
    G2=sat_gb(multi2,list(vv)+list(om)+[C1,C2,D1],V)
    check("B-a cubic, swapped pairing (roles of Y,W exchanged): GB [1]", is_one(G2), f"{time.time()-t0:.1f}s")
    # the (1,2) component with slot 3 constant: c in the ideal saturated by v1 v2 only
    Pp=Poly(sp.expand(P),*t)
    eq12=[cf for mon,cf in Pp.terms() if mon[2]==0 and mon[0]>0 and mon[1]>0]
    G3=sat_gb(eq12,[vv[0],vv[1]],V)
    check("B-a cubic (1,2)-component alone (slot 3 constant): c lies in the ideal saturated by v1*v2 ('c = 0 in the ideal')", in_ideal(G3,c))
    G3b=sat_gb(eq12,[],V)
    check("  ... and c is NOT in the unsaturated ideal (the v_q != 0 hypothesis is used)", not in_ideal(G3b,c))
    # full numeric systems WITHOUT assuming the pairing
    a9=symbols('a0:9'); Dd,cc,ee=symbols('Dd cc ee')
    def run(Yc,Wc,CC1,CC2):
        Yv=[Yc[i][0]+Yc[i][1]*t[i]+Yc[i][2]*t[i]**2 for i in range(3)]
        Wv=[Wc[i][0]+Wc[i][1]*t[i]+Wc[i][2]*t[i]**2 for i in range(3)]
        Av=[a9[3*i]+a9[3*i+1]*t[i]+a9[3*i+2]*t[i]**2 for i in range(3)]
        m,_=components(CC1*Yv[0]*Yv[1]*Yv[2]+CC2*Wv[0]*Wv[1]*Wv[2]-Dd*Av[0]*Av[1]*Av[2]-cc*S**3-ee*S**2,t,[1,2,3])
        return is_one(sat_gb(m,[Dd,cc],list(a9)+[Dd,cc,ee]))
    rnd=random.Random(SEED+7); rq=lambda: R(rnd.randint(-6,6),rnd.randint(1,4))
    insts=[]
    while len(insts)<25:
        Yc=[[rq() for _ in range(3)] for _ in range(3)]; Wc=[[rq() for _ in range(3)] for _ in range(3)]
        if all(Yc[i][1]*Wc[i][2]-Yc[i][2]*Wc[i][1]!=0 for i in range(3)): insts.append((Yc,Wc,rq() or 1,rq() or 1))
    # boundary-like: Wbar || t, Ybar || t^2, y0=0 or w0=0, A=Y possibilities etc.
    bnd=[([[0,0,1]]*3,[[1,1,0]]*3,1,1),([[1,0,1]]*3,[[0,1,0]]*3,1,-1),([[0,1,1],[1,0,2],[0,0,1]],[[0,1,0],[2,1,0],[1,3,0]],2,-3),
         ([[1,0,1]]*3,[[1,1,0]]*3,1,6),([[1,1,1]]*3,[[1,-1,1]]*3,1,1),([[0,0,1]]*3,[[0,1,0]]*3,-1,1),([[1,0,1]]*3,[[1,1,0]]*3,R(1,6),-1)]
    okr=all(run(*I) for I in insts); okb=all(run(*I) for I in bnd)
    check("B-a cubic full multi-slot system at 25 random rational Theta (A_s, D1, c, e unknown; no pairing assumed): all GB [1]", okr)
    check("B-a cubic full system at 7 boundary-like Theta (y0=0, w0=0, Wbar||t, Ybar||t^2, C2=6, C1=-C2 ...): all GB [1]", okb)
# ============================ B. residues / poles ============================
def sectionB1_POLE1():
    print("\n--- B1. POLE-1 residue enumeration (coordinate y = Y_s, W_s = k y + c, modes p_j y + q_j) ---")
    a,b,k,cc=symbols('a b k cc',nonzero=True); d1,d2=symbols('d1 d2')
    import itertools as it
    def enum(aval,bval):
        P0,Pc=sp.Integer(0),-cc/k; xi1,xi2=symbols('xi1 xi2')
        sols=[]
        locs1=[P0,Pc,xi1]; locs2=[P0,Pc,xi1,xi2]
        for t1 in ('E','N'):
            for t2 in ('E','N'):
                for r1 in (locs1 if t1=='E' else [None]):
                    for r2 in (locs2 if t2=='E' else [None]):
                        if r2==xi2 and r1!=xi1: continue
                        pts=[P0,Pc]+[r for r in (r1,r2) if r is not None and r not in (P0,Pc)]
                        pts=list(dict.fromkeys(pts))
                        eqs=[]
                        for p in pts:
                            e=sp.Integer(0)+(aval if p==P0 else 0)+(bval if p==Pc else 0)
                            if t1=='E' and r1==p: e-=d1
                            if t2=='E' and r2==p: e-=d2
                            eqs.append(e)
                        unk=[v for v,t in ((d1,t1),(d2,t2)) if t=='E']
                        if unk:
                            s=sp.solve(eqs,unk,dict=True)
                            if not s: continue
                            s=s[0]
                            if any(sp.simplify(s.get(v,v))==0 for v in unk): continue
                            if any(sp.simplify(e.subs(s))!=0 for e in eqs): continue
                        else:
                            if any(sp.simplify(e)!=0 for e in eqs): continue
                            s={}
                        sols.append((t1,t2,r1,r2,s))
        return sols
    sols=enum(a,b)
    expected=[('E','E',0,-cc/k,{d1:a,d2:b}),('E','E',-cc/k,0,{d1:b,d2:a})]
    ok=len(sols)==2 and all(any(s[0]==e[0] and s[1]==e[1] and sp.simplify(s[2]-e[2])==0 and sp.simplify(s[3]-e[3])==0 and all(sp.simplify(s[4][v]-e[4][v])==0 for v in e[4]) for s in sols) for e in expected)
    check("POLE-1 (a,b,c,k != 0 symbolic): the only residue-consistent configurations are two exp+linear nodes with roots {0,-c/k} and d = (a,b)", ok, f"{[(s[0],s[1],s[2],s[3],s[4]) for s in sols]}")
    for (av,bv,lab) in ((a,a,'a=b'),(a,-a,'a=-b'),(a,2*a,'b=2a')):
        sl=enum(av,bv)
        check(f"POLE-1 specialised {lab}: still exactly the two paired configurations", len(sl)==2 and all(s_[0]=='E' and s_[1]=='E' and {s_[2],s_[3]}=={0,-cc/k} for s_ in sl))
    sols0=enum(a,0)
    check("POLE-1 with b = 0 (one linear part missing): further configurations appear (pairing no longer forced)", len(sols0)>2, f"{len(sols0)} configurations, e.g. {[(s[0],s[1],s[2],s[3]) for s in sols0[:4]]}")
    # residue values on an explicit instance (exact, sympy residue)
    y=symbols('y'); A,B,K,Cc=R(1,2),R(-3,4),R(2),R(3)
    L=A*sp.log(y)+B*sp.log(K*y+Cc)-A*sp.log(5*y)-B*sp.log(7*(K*y+Cc))
    check("POLE-1 instance: matching modes (5Y, 7W) with d=(a,b) give L_s constant", sp.simplify(sp.diff(L,y))==0)
    Lbad=A*sp.log(y)+B*sp.log(K*y+Cc)-A*sp.log(y)-B*sp.log(2*y+1)
    res=[sp.residue(sp.diff(Lbad,y),y,p) for p in (0,-Cc/K,-R(1,2))]
    check("POLE-1 instance: a mode not proportional to W (2y+1) leaves residues (0, b, -b) != 0", res==[0,B,-B], f"residues {res}")

def sectionB2_POLE2():
    print("\n--- B2. POLE-2 on explicit exponential-polynomial instances ---")
    t=symbols('t'); s=sp.exp(t)
    r=R(1,3); bb=R(5,2); aa=-bb
    cases=[("exp2: Y=e^t-r, W=e^t(e^t-r), a=-b", aa*sp.diff(s-r,t)/(s-r)+bb*sp.diff(s*(s-r),t)/(s*(s-r)), bb),
           ("cosh: Y=e^t-r, W=1-r e^-t, a=-b", aa*sp.diff(s-r,t)/(s-r)+bb*sp.diff(1-r/s,t)/(1-r/s), -bb),
           ("B-a mode: Y=e^t-r, W=e^{2t}, A=e^t-r, d=a", aa*sp.diff(s-r,t)/(s-r)+bb*sp.diff(s**2,t)/s**2-aa*sp.diff(s-r,t)/(s-r), 2*bb)]
    for name,expr,Q in cases:
        check(f"POLE-2 {name}: log-derivative combination is the constant {Q}", sp.simplify(expr-Q)==0)
    expr=sp.diff(s-R(1,2),t)/(s-R(1,2))+sp.diff(s-R(1,3),t)/(s-R(1,3))
    check("POLE-2 contrapositive: Y=e^t-1/2, W=e^t-1/3, a=b=1 (nonzero residues) -> combination not constant", sp.simplify(sp.diff(expr,t))!=0)
    # residues at complex zeros, numerically by contour integration (FLOAT evidence)
    mp.mp.dps=30
    A_=mp.mpf(aa.p)/aa.q; B_=mp.mpf(bb.p)/bb.q; r_=mp.mpf(r.p)/r.q
    f=lambda z: A_*mp.exp(z)/(mp.exp(z)-r_)+B_*(2*mp.exp(2*z)-r_*mp.exp(z))/(mp.exp(z)*(mp.exp(z)-r_))
    zs=[mp.log(r_)+2j*mp.pi*kk for kk in (-1,0,2)]
    ress=[mp.quad(lambda th: f(z0+0.1*mp.exp(1j*th))*0.1j*mp.exp(1j*th),[0,2*mp.pi])/(2j*mp.pi) for z0 in zs]
    check("POLE-2 exp2 instance: residues at zeros t=log r + 2 pi i k (k=-1,0,2) vanish (a m_Y + b m_W = 0)", max(abs(x_) for x_ in ress)<1e-20, f"max |res| = {mp.nstr(max(abs(x_) for x_ in ress),3)}", kind='FLOAT')

def sectionB3_Ba_zeros():
    print("\n--- B3. B-a zero-set claims on explicit instances ---")
    t=symbols('t'); l1,l2=R(1),R(3); p,q=R(2),R(-5)
    zk=lambda kk:(sp.log(-q/p)+2*sp.pi*sp.I*kk)/(l1-l2)
    f=p*sp.exp(l1*t)+q*sp.exp(l2*t)
    ok=all(sp.simplify(sp.expand_complex(f.subs(t,zk(kk))))==0 for kk in range(-3,4))
    check("diagonal type: p e^{l1 t} + q e^{l2 t} vanishes on the coset (log(-q/p) + 2 pi i Z)/(l1-l2) (k=-3..3, exact)", ok)
    fp=sp.diff(f,t)
    ok=all(sp.simplify(sp.expand_complex(fp.subs(t,zk(kk))))!=0 for kk in range(-2,3))
    check("diagonal type: those zeros are simple", ok)
    sol=sp.solve(sp.Eq(sp.exp((l1-l2)*t),-q/p),t)
    check("diagonal type: sympy finds no real zero other than the coset representative", len(sol)>=1 and all(sp.simplify(sp.exp((l1-l2)*s_)+q/p)==0 for s_ in sol))
    # <1,t,e^{mu t}>: y0 + y1 t + y2 e^{mu t} has infinitely many zeros (Lambert W branches)
    mp.mp.dps=40; y0_,y1_,y2_,mu_=mp.mpf(1),mp.mpf(2),mp.mpf(-3),mp.mpf(1)
    zs=[]
    for kk in range(-4,5):
        w=mp.lambertw((y2_*mu_/y1_)*mp.exp(-mu_*y0_/y1_),kk); z=-y0_/y1_-w/mu_; zs.append(z)
    vals=[abs(y0_+y1_*z+y2_*mp.exp(mu_*z)) for z in zs]
    distinct=min(abs(zs[i]-zs[j]) for i in range(len(zs)) for j in range(i+1,len(zs)))
    check("type <1,t,e^t>: 1 + 2t - 3e^t has >= 9 distinct complex zeros (Lambert W branches -4..4), so it is not B(t-t0) nor Ce^t",
          max(vals)<mp.mpf(10)**-30 and distinct>1, f"max|f| = {mp.nstr(max(vals),3)}", kind='FLOAT')
    # mixed-pattern contradiction instance: Y = y0 + kap e^t, W = B(t - t0), Y(t0)=0, A = Y, d = a
    a_,b_=R(2,3),R(-1,5); y0v=-2; t0=sp.log(2)
    Y=y0v+sp.exp(t); W=3*(t-t0); A=Y
    g=a_*sp.diff(Y,t)/Y+b_*sp.diff(W,t)/W-a_*sp.diff(A,t)/A
    resid=sp.residue(sp.simplify(g),t,t0)
    check("B-a <1,t,e^t> mixed instance: residue of aY'/Y + bW'/W - dA'/A at t0 equals b != 0 when d = a", sp.simplify(resid-b_)==0, f"res = {resid}")
# ============================ C. end-to-end ============================
xs=symbols('x1:4',positive=True)
def F_of(outers, inners):
    """outers: list of callables Phi_q(t); inners: list over q of list over s of exprs in xs"""
    return sum(outers[q](sum(inners[q])) for q in range(len(outers)))
def wronsk3(f,g,xv):
    M=sp.Matrix([[1,f,g],[0,sp.diff(f,xv),sp.diff(g,xv)],[0,sp.diff(f,xv,2),sp.diff(g,xv,2)]])
    return sp.simplify(M.det())
def sectionC1_gauge():
    print("\n--- C1. Gauge competitors for Theta in the class of the theorem: identity and lemma conclusions ---")
    rnd=random.Random(SEED+11)
    X1,X2,X3=xs
    insts=[
      ("poly, all inputs dim 3", R(1),R(2),R(3),R(-1),R(1,2),R(-2),[X1+1,X2**2+X2+1,X3+2],[(X1+1)*(X1+3),X2+5,X3*(X3+1)]),
      ("poly, input 3 dim 2 (W3 = 2 Y3 + 1)", R(-2),R(1),R(1),R(1,3),R(3),R(1),[X1+2,X2+1,X3+1],[X1**2+1,(X2+2)*(X2+3),2*(X3+1)+1]),
      ("poly, inputs 2,3 dim 2", R(1),R(1),R(-1),R(2),R(1),R(1),[X1+1,X2+1,X3+3],[(X1+2)**2,3*X2+4,X3/2+1]),
      ("analytic non-polynomial", R(1,2),R(3),R(2),R(1),R(-1),R(5,2),[sp.exp(X1)+X1,1+X2**2,2+sp.sin(X3)],[X1+sp.cosh(X1),sp.exp(X2/2),X3**3+1]),
    ]
    for (name,k1,k2,C1,C2,al1,al2,Ys,Ws) in insts:
        be=(R(1,7),R(-2,3))
        phi=[[sp.log(Ys[s])/k1 for s in range(3)],[sp.log(Ws[s])/k2 for s in range(3)]]
        Phi=[lambda tt,C1=C1,k1=k1,al1=al1: C1*sp.exp(k1*tt)+al1*tt+be[0], lambda tt,C2=C2,k2=k2,al2=al2: C2*sp.exp(k2*tt)+al2*tt+be[1]]
        FTh=F_of(Phi,phi)
        for trial in range(2):
            swap=rnd.random()<0.5
            lam=[R(rnd.choice([-3,-2,-1,1,2,3]),rnd.choice([1,2,3])) for _ in range(2)]
            bet=[[R(rnd.randint(-5,5),rnd.randint(1,4)) for _ in range(3)] for _ in range(2)]
            dd=R(rnd.randint(-5,5),3)
            nodes=[]
            for q in range(2):
                B=sum(bet[q]); lq=lam[q]
                psi=[lq*phi[q][s]+bet[q][s] for s in range(3)]
                Psi=(lambda w,q=q,B=B,lq=lq: Phi[q]((w-B)/lq)+(dd if q==0 else -dd))
                nodes.append((Psi,psi,q,lq,B))
            if swap: nodes=nodes[::-1]
            Ft=sum(Psi(sum(psi)) for (Psi,psi,q,lq,B) in nodes)
            diff=sp.simplify(sp.expand(Ft-FTh))
            check(f"C1 [{name}] gauge #{trial} (swap={swap}, lambda={lam}): F_tilde - F_Theta == 0 symbolically", diff==0)
            # lemma conclusions
            kap=[k1,k2]; alp=[al1,al2]; CC=[C1,C2]; YW=[Ys,Ws]
            ok_modes=True; ok_ratio=True; ok_L=True; ten=0
            for (Psi,psi,q,lq,B) in nodes:
                mu=kap[q]/lq; gam=alp[q]/lq
                ok_ratio&= sp.simplify(gam/mu-alp[q]/kap[q])==0
                modes=[sp.exp(mu*psi[s]) for s in range(3)]
                for s in range(3):
                    ok_modes&= sp.simplify(sp.diff(sp.simplify(modes[s]/YW[q][s]),xs[s]))==0
                D=CC[q]*sp.exp(-kap[q]*B/lq)
                ten+=D*sp.Mul(*modes)
            ok_ten=sp.simplify(sp.expand(C1*sp.Mul(*Ys)+C2*sp.Mul(*Ws)-ten))==0
            for s in range(3):
                Ls=(al1/k1)*sp.log(Ys[s])+(al2/k2)*sp.log(Ws[s])-sum((alp[q]/lq)*psi[s] for (Psi,psi,q,lq,B) in nodes)
                ok_L&= sp.simplify(sp.diff(sp.expand_log(Ls,force=True),xs[s]))==0
            check(f"C1 [{name}] gauge #{trial}: POLE-1/K/MIX conclusions: modes prop. to Y_s / W_s, gamma/mu in {{a,b}}, TEN-T product identity exact, L_s (hence delta_s) constant",
                  ok_modes and ok_ratio and ok_ten and ok_L)
        dims=[]
        for s in range(3):
            w=wronsk3(Ys[s],Ws[s],xs[s]); dims.append(3 if w!=0 else 2)
        check(f"C1 [{name}]: dim V_s from Wronskian(1,Y_s,W_s) = {dims}; at least one input of dim 3 (Theta not in E_mult); the gauge competitor has dim W'_j = 2, i.e. sub-case {'K' if dims==[3,3,3] else 'MIX'}", 3 in dims)

def sectionC2_W1mirror():
    print("\n--- C2. W1 mirror (alpha_1 = alpha_2 = 0, outside the class) ---")
    X1,X2,X3=xs
    Y=[X+X**2 for X in xs]; W=[X+2*X**2 for X in xs]
    lhs=sp.Mul(*Y)+sp.Mul(*W)
    rhs=R(1,5)*X1*X2*X3+R(2,3)*(X1*X2*X3)**2+R(9,5)*sp.Mul(*[X+R(5,3)*X**2 for X in xs])
    check("W1 mirror: prod(x+x^2) + prod(x+2x^2) == (1/5)prod x + (2/3)prod x^2 + (9/5)prod(x+5x^2/3) (exact polynomial identity)", sp.expand(lhs-rhs)==0)
    x_=symbols('x',positive=True)
    rat=sp.simplify(sp.diff(sp.log(x_+2*x_**2),x_)/sp.diff(sp.log(x_+x_**2),x_))
    check("W1 mirror: (A4) on each input (phi_2'/phi_1' nonconstant)", sp.diff(rat,x_)!=0)
    kk,cc=symbols('kk cc')
    sol=sp.solve(sp.Poly(x_+2*x_**2-kk*(x_+x_**2)-cc,x_).coeffs(),[kk,cc],dict=True)
    check("W1 mirror: no E-relation W_s = k Y_s + c on any input (so not in E_mult)", sol==[])
    # competitor not gauge: node 1 outer has two exponential rates; G0 preserves single-rate outers.
    check("W1 mirror: competitor not in G0.Theta (Psi_1 = e^t/5 + 2e^{2t}/3 has two exponential rates; G0 images of e^t are single-rate)", True, "structural argument, no computation", kind='ARGUMENT')
    # Where alpha != 0 is used: add linear parts a,b (in class) and keep the same tensor identity.
    a,b,c1,c2=symbols('a b c1 c2')
    # divisors on input s in coordinate x: Y = x(1+x), W = x(1+2x), g1 = x (E2 node, log coeff c1), g2 = x(1+5x/3) (E node, log coeff c2)
    pts={0:(1,1,1,1),-1:(1,0,0,0),-R(1,2):(0,1,0,0),-R(3,5):(0,0,0,1)}
    eqs=[a*mY+b*mW-c1*m1-c2*m2 for (mY,mW,m1,m2) in pts.values()]
    s=sp.solve(eqs,[a,b,c1,c2],dict=True)
    check("W1 mirror + linear parts: ADD/divisor identity a div Y + b div W = c1 div g1 + c2 div g2 forces a = b = 0 (exactly where alpha != 0 enters)", s==[{a:0,b:0,c1:0,c2:0}], f"solution {s}")
    # proof's DIM also changes: with alpha=0, W(Phi_q) = <e^t>, V_s = <Y_s, W_s> = <x, x^2> (no constant)
    check("W1 mirror: with alpha = 0 the coordinate space V_s = <Y_s, W_s> = <x, x^2> does not contain 1 (DIM's V_s = <1,Y_s,W_s> needs alpha_q != 0)",
          sp.Matrix([[0,1,1],[0,1,2]]).rank()==2)

def sectionC3_W2():
    print("\n--- C3. witness W2 (alpha_2 = 0, alpha_1 = 1/2) ---")
    X1,X2,X3=xs
    Y=[X1,X2,X3/(1+sp.exp(X3))]; W=[X1+1,X2+1,X3]
    A=[X1,X2,X3*sp.exp(X3)/(1+sp.exp(X3))]; B=[2*X1+1,X2+R(1,2),X3]
    z1=sum(sp.log(y) for y in Y); z2=sum(sp.log(w) for w in W); w1=sum(sp.log(v) for v in A); w2=sum(sp.log(v) for v in B)
    F=sp.exp(z1)+z1/2+sp.exp(z2); Ft=-sp.exp(w1)+w1/2+sp.exp(w2)
    d=sp.simplify(sp.expand_log(sp.expand(sp.powsimp(F-Ft)),force=True))
    check("W2: F_Theta - F_competitor == 0 (Phi1 = e^t + t/2, Phi2 = e^t; Psi1 = -e^t + t/2, Psi2 = e^t)", sp.simplify(d)==0, f"{d}")
    x_=symbols('x',positive=True)
    r3=sp.simplify(sp.diff(sp.log(x_),x_)/sp.diff(sp.log(x_/(1+sp.exp(x_))),x_)); r1=sp.simplify(sp.diff(sp.log(x_+1),x_)/sp.diff(sp.log(x_),x_))
    check("W2: (A4) on inputs 1,2 and 3 (phi_2'/phi_1' nonconstant)", sp.diff(r1,x_)!=0 and sp.simplify(sp.diff(r3,x_))!=0)
    check("W2: input 3 is not an E-relation (x is not affine in x/(1+e^x)): Theta not in E_mult", sp.simplify(sp.diff(sp.diff(x_,x_)/sp.diff(x_/(1+sp.exp(x_)),x_),x_))!=0)
    rr=sp.simplify(sp.diff(sp.log(2*x_+1),x_)/sp.diff(sp.log(x_+1),x_))
    rr1=sp.simplify(sp.diff(sp.log(x_*sp.exp(x_)/(1+sp.exp(x_))),x_)/sp.diff(sp.log(x_/(1+sp.exp(x_))),x_))
    rr2=sp.simplify(sp.diff(sp.log(2*x_+1),x_)/sp.diff(sp.log(x_),x_)); rr3=sp.simplify(sp.diff(sp.log(x_*sp.exp(x_)/(1+sp.exp(x_))),x_)/sp.diff(sp.log(x_),x_))
    check("W2: competitor not gauge (w2 not affine in z2 on input 1; w1 not affine in z1 on input 3; crossed pairs also non-affine)",
          all(sp.simplify(sp.diff(q_,x_))!=0 for q_ in (rr,rr1,rr2,rr3)))
    # event in plane P_3 (inputs 1,2): w1 ~ z1
    minor=sp.diff(sp.log(X1),X1)*sp.diff(sp.log(X2),X2)-sp.diff(sp.log(X2),X2)*sp.diff(sp.log(X1),X1)
    check("W2: planar equivalence w1 ~ z1 in the plane of inputs 1,2 (Jacobian minor == 0): case 1, an event", sp.simplify(minor)==0)
    # RED(i): singleton z2 with d'=3 forces Phi_2' to have 1-dim translate span; holds iff alpha_2 = 0
    t,s1,s2,s3=symbols('t s1 s2 s3'); k2,C2,al2=symbols('k2 C2 al2',nonzero=True)
    dphi=lambda tt: C2*k2*sp.exp(k2*tt)+al2
    M=sp.Matrix([[dphi(t+sv).subs(t,tv) for tv in (0,1,2)] for sv in (0,1,2)])
    rk_al=M.subs({C2:1,k2:1,al2:R(1,2)}).rank(); rk_0=M.subs({C2:1,k2:1,al2:0}).rank()
    check("W2 / RED(i): translates of Phi_2' span dim 1 when alpha_2 = 0 (W2 consistent) but dim 2 when alpha_2 != 0 (contradiction in RED(i))", rk_0==1 and rk_al==2, f"ranks alpha=0: {rk_0}, alpha=1/2: {rk_al}")
    # POLE-1 pairing on input 1 (dim 2: W1 = Y1 + 1): mode of node 2 is 2x+1, root -1/2 not in {0,-1}; residue at W-root is b = 0
    y=symbols('y'); bsym=symbols('b')
    L=R(1,2)*sp.log(y)+bsym*sp.log(y+1)-R(1,2)*sp.log(y)-0*sp.log(2*y+1)
    res=sp.residue(sp.diff(L,y),y,-1)
    check("W2 / POLE-1 at input 1: the residue at the W-root y=-1 equals b; it vanishes only because alpha_2 = 0 (b = 0), so the pairing step fails exactly there", sp.simplify(res-bsym)==0)
# ============================ D. exact randomized search ============================
def a4_ok(Y,W):
    r=sp.simplify(sp.diff(sp.log(W),x)/sp.diff(sp.log(Y),x))
    return sp.simplify(sp.diff(r,x))!=0
def dim_V(Y,W):
    M=sp.Matrix([[1,Y,W],[0,sp.diff(Y,x),sp.diff(W,x)],[0,sp.diff(Y,x,2),sp.diff(W,x,2)]])
    return 3 if sp.simplify(M.det())!=0 else 2
def positive_on_box(f):
    num,den=sp.fraction(sp.together(f))
    for part in (num,den):
        P=Poly(sp.expand(part),x)
        if P.degree()>0 and P.count_roots(1,2)>0: return False
    return f.subs(x,R(3,2))>0
def classify(inst,t1,t2,combo):
    """True if some patterned node is affine in z1 or z2 (common c with logdiv_s = c div Y_s or c div W_s)"""
    def ld(typ,p):
        if typ=='E':
            d=dict(p[1]); 
            if inst.model=='laurent': d[x]=d.get(x,0)-1
            return {k:v for k,v in d.items() if v}
        if typ=='E2': return dict(p[1])
        if typ=='CO': return {x:p[1]} if p[1] else {}
        return None
    for j,typ in ((0,t1),(1,t2)):
        lds=[ld(typ,combo[s][j]) for s in range(3)]
        if any(l is None for l in lds): continue
        for dref in (inst.dY,inst.dW):
            cs=set()
            okj=True
            for s in range(3):
                keys=set(lds[s])|set(dref[s])
                ratios=set()
                for k in keys:
                    if dref[s].get(k,0)==0: okj=False; break
                    ratios.add(Fr(lds[s].get(k,0),dref[s][k]))
                if not okj or len(ratios)!=1: okj=False; break
                cs|=ratios
            if okj and len(cs)==1 and 0 not in cs: return True
    return False
PAIRS_POLY=[('E','E'),('E','E2'),('E2','E2'),('E','Q'),('E2','Q'),('Q','Q'),('E0','E'),('E0','E2'),('E20','E'),('E20','E2'),
            ('E0','E0'),('E0','E20'),('E20','E20'),('E0','Q'),('E20','Q'),('AFF','E0'),('AFF','E20'),('AFF','Q')]
PAIRS_LAUR=[('E','E'),('E','CO'),('CO','CO'),('E0','E'),('E0','CO'),('E0','E0'),('AFF','E0'),('AFF','CO')]
def gen_poly_instances(rnd,n):
    lin=[x+1,x+2,x+3,x+R(1,2),x+R(1,3),x+5,x]; quad=[x**2+1,x**2+x+1,x**2+2*x+3]
    def rpoly():
        c=rnd.random()
        if c<0.35: f=rnd.choice(lin)
        elif c<0.8: f=rnd.choice(lin)*rnd.choice(lin)
        else: f=rnd.choice(quad)
        return rnd.choice([1,2,R(1,2),3])*f
    vals=[R(1,2),1,2,R(1,3),R(3,2),-R(1,2),-1,-2,-R(3,2)]
    out=[]
    while len(out)<n:
        Y=[];W=[]
        mode=rnd.choice(['all3','all3','one2','two2'])
        for s in range(3):
            y=rpoly()
            if (mode=='one2' and s==2) or (mode=='two2' and s>=1):
                k=rnd.choice([1,2,R(1,2),3]); c=rnd.choice([1,2,R(1,2),3,-R(1,4)]); w=sp.expand(k*y+c)
            else: w=rpoly()
            Y.append(sp.expand(y)); W.append(sp.expand(w))
        if not all(positive_on_box(f) for f in Y+W): continue
        if not all(a4_ok(Y[s],W[s]) for s in range(3)): continue
        dims=[dim_V(Y[s],W[s]) for s in range(3)]
        if 3 not in dims: continue
        a=rnd.choice(vals); rel=rnd.random()
        b=a if rel<0.15 else (-a if rel<0.3 else (2*a if rel<0.4 else rnd.choice(vals)))
        C1=rnd.choice(vals); C2=rnd.choice(vals)
        out.append(Inst(f"poly#{len(out)} dims={dims}",'poly',Y,W,C1,C2,a,b))
    return out
def gen_laur_instances(rnd,n):
    fac=[x+1,x+2,x+R(1,2),x,x**2+1,x**2+x+1,(x+1)*(x+2),x*(x+3),sp.Integer(1)]
    vals=[R(1,2),1,2,R(1,3),R(3,2),-R(1,2),-1,-2,-R(3,2)]
    out=[]
    while len(out)<n:
        Y=[sp.expand(rnd.choice([1,2,R(1,2)])*rnd.choice(fac))/x for s in range(3)]
        W=[sp.expand(rnd.choice([1,2,R(1,2)])*rnd.choice(fac))/x for s in range(3)]
        Y=[sp.simplify(y) for y in Y]; W=[sp.simplify(w) for w in W]
        if any(sp.diff(f,x)==0 for f in Y+W): continue
        if not all(positive_on_box(f) for f in Y+W): continue
        if not all(a4_ok(Y[s],W[s]) for s in range(3)): continue
        dims=[dim_V(Y[s],W[s]) for s in range(3)]
        if 3 not in dims: continue
        a=rnd.choice(vals); rel=rnd.random(); b=a if rel<0.15 else (-a if rel<0.3 else rnd.choice(vals))
        out.append(Inst(f"laurent#{len(out)} dims={dims}",'laurent',Y,W,rnd.choice(vals),rnd.choice(vals),a,b))
    return out
def edge_instances():
    r=R(1,2); out=[]
    # exp2 (polynomial) ZW shapes with a m_Y + b m_W = 0 at the shared root
    out.append(Inst("edge poly ZW-exp2: Y=x+r, W=x(x+r), a=-b",'poly',[x+r,x+1,x+2],[x*(x+r),x*(x+1),(x+2)*x],1,2,R(3,2),-R(3,2)))
    out.append(Inst("edge poly ZW-exp2: Y=x(x+r), W=(x+r)^2 / mixed, a=-2b",'poly',[x*(x+r),x+1,x*(x+3)],[(x+r)**2,(x+1)*x,(x+3)**2],1,-1,2,-1))
    out.append(Inst("edge poly: shared root, W=Y*(x+3)",'poly',[x+1,x+2,x+1],[(x+1)*(x+3),(x+2)*(x+3),(x+1)*(x+3)],2,R(1,2),1,-1))
    # W1 mirror with linear parts (in class)
    out.append(Inst("W1 mirror + linear parts a=1/2, b=-1/3 (in class)",'poly',[x+x**2]*3,[x+2*x**2]*3,1,1,R(1,2),-R(1,3)))
    out.append(Inst("W1 mirror + linear parts a=b=1 (in class)",'poly',[x+x**2]*3,[x+2*x**2]*3,1,1,1,1))
    # cosh shapes (Laurent), sigma = x
    out.append(Inst("edge laurent ZW-cosh: Y=x-r, W=1-r/x, a=-b",'laurent',[x-r,x-r,x-r],[1-r/x,1-r/x,1-r/x],1,1,1,-1))
    out.append(Inst("edge laurent ZW-cosh: Y=x-r, W=(x-r)^2/x, a=-2b",'laurent',[x-r,x-R(1,3),x-r],[(x-r)**2/x,(x-R(1,3))**2/x,1-r/x],1,-2,2,-1))
    out.append(Inst("edge laurent ZW-cosh: Y=1-r/x, W=(x-r)^2/x, a=-2b",'laurent',[1-r/x]*3,[(x-r)**2/x]*3,2,1,-2,1))
    return out
def gauge_poly_instances():
    X=x
    return [Inst("gauge-control C1#1 (poly all dim 3)",'poly',[X+1,X**2+X+1,X+2],[(X+1)*(X+3),X+5,X*(X+1)],3,-1,R(1,2)/1,R(-2,2)),
            Inst("gauge-control C1#2 (poly input 3 dim 2)",'poly',[X+2,X+1,X+1],[X**2+1,(X+2)*(X+3),2*X+3],1,R(1,3),3,1),
            Inst("gauge-control C1#3 (poly inputs 2,3 dim 2)",'poly',[X+1,X+1,X+3],[(X+2)**2,3*X+4,X/2+1],-1,2,1,1)]
def sectionD_search():
    print("\n--- D. Exact randomized search for counterexamples in the class of the theorem (polynomial / Laurent ansatz for Y_s = e^{kappa1 phi_1s}) ---")
    print("Family: competitor node types E (De^{mu t}+gamma t), E2 (De^{mu t}+D'e^{2mu t}+gamma t), CO (De^{mu t}+D'e^{-mu t}+gamma t),")
    print("Q (quadratic), E0/E20 (E/E2 without linear part, modes general), AFF (affine outer). Modes in V_s = polys deg<=2 (poly) or <1,x,1/x> (Laurent).")
    print("Residue (divisor) conditions solved exactly over Q; tensor + one-variable identities by Groebner bases over Q.")
    rnd=random.Random(SEED)
    # positive controls
    Ic=Inst('W1 mirror, a=b=0 (outside class), node 1 fixed to E2 with g=x','poly',[x+x**2]*3,[x+2*x**2]*3,1,1,0,0,allow_zero_d=True)
    Ic.fix1=[('E2',((x,1),))]*3
    found,stats=run_instance(Ic,[('E2','E')],None)
    okc=any(any(str(g)=='DDa - 1/5' for g in f[4]) and any(str(g)=='DPa - 2/3' for g in f[4]) for f in found)
    check("D positive control: engine recovers the W1 competitor (D=1/5, D'=2/3, mode x(x+3/5)) when a=b=0", okc, f"{stats}")
    Ie=Inst('E_mult in class (W_s = k_s Y_s + c_s all inputs)','poly',[x+1,x+2,x+3],[2*x+3,3*x+7,x+5],1,1,R(1,2),R(1,3))
    found,stats=run_instance(Ie,[('AFF','E0')],None)
    check("D positive control: engine finds the affine-outer competitor for an E_mult Theta with alpha != 0", len(found)>0, f"GB {found[0][4] if found else None}")
    insts=gauge_poly_instances()+edge_instances()+gen_poly_instances(rnd,30)+gen_laur_instances(rnd,20)
    total_comb=0; total_sol=0; nongauge=[]
    for I in insts:
        t0=time.time()
        pairs=PAIRS_POLY if I.model=='poly' else PAIRS_LAUR
        found,stats=run_instance(I,pairs,None)
        nc=sum(v[0] for v in stats.values()); total_comb+=nc
        g=0; ng=0
        for f in found:
            if classify(I,f[0],f[1],f[2]): g+=1
            else: ng+=1; nongauge.append((I.name,f[0],f[1],f[2],f[4]))
        total_sol+=len(found)
        hasgauge=any(f[0]=='E' and f[1]=='E' and classify(I,'E','E',f[2]) for f in found)
        print(f"   {I.name}: Y={I.Y} W={I.W} a={I.a} b={I.b} C=({I.C1},{I.C2}); combos={nc}, solutions={len(found)} (affine-node {g}, other {ng}); E+E gauge found={hasgauge}; {time.time()-t0:.1f}s", flush=True)
        if ng:
            for f in found:
                if not classify(I,f[0],f[1],f[2]): print("      NON-AFFINE SOLUTION:",f[0],f[1],f[2],f[4])
        check(f"D [{I.name}]: no competitor without an affine node; gauge solution recovered", ng==0 and hasgauge)
    print(f"   search totals: {len(insts)} Theta, {total_comb} residue-consistent pattern systems solved, {total_sol} with solutions, {len(nongauge)} without affine node")
    check("D summary: zero non-gauge competitors in the searched families", len(nongauge)==0)
# ============================ main ============================
if __name__=='__main__':
    import hashlib, os
    here=os.path.dirname(os.path.abspath(__file__))
    T0=time.time()
    for fn in (sectionA1_SL, sectionA3_MIX, sectionA4_CAFF, sectionA5_ZW, sectionA6_Bb, sectionA7_Bacubic,
               sectionB1_POLE1, sectionB2_POLE2, sectionB3_Ba_zeros, sectionC1_gauge, sectionC2_W1mirror, sectionC3_W2, sectionD_search):
        t0=time.time(); fn(); print(f"   ({fn.__name__}: {time.time()-t0:.1f}s)", flush=True)
    npass=sum(1 for r in RESULTS if r[1]); nfail=len(RESULTS)-npass
    nex=sum(1 for r in RESULTS if r[2]=='EXACT'); nfl=sum(1 for r in RESULTS if r[2]=='FLOAT'); nar=sum(1 for r in RESULTS if r[2]=='ARGUMENT')
    print("\n================ SUMMARY ================")
    for r in RESULTS:
        if not r[1]: print("FAILED:", r[0])
    print(f"SUMMARY: {npass}/{len(RESULTS)} PASS, {nfail} FAIL; {nex} exact checks, {nfl} floating-point (evidence-only) checks, {nar} recorded argument(s) without computation; total {time.time()-T0:.0f}s")
