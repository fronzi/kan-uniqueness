"""Test laws used by the exact-data reconstruction checks, as SymPy expressions.

Each entry gives the input symbols x, the function F, the number m of hidden nodes of a known
representation (None if not fixed) and a class label. Same content as the law list used by
reconstruction_common.known_theta.
"""
import sympy as sp


def X(n):
    return sp.symbols('x1:%d' % (n + 1), positive=True)


def laws():
    L = {}
    x = X(4); L['I1'] = dict(x=x, F=sp.sqrt(sum(v**2 for v in x)) + sp.Mul(*x), m=2, cls='I')
    x = X(5); L['I2'] = dict(x=x, F=sp.sqrt(sum(v**2 for v in x)) + sp.Mul(*x), m=2, cls='I')
    x = X(6); L['I3'] = dict(x=x, F=sp.sqrt(sum(v**2 for v in x)) + sp.Mul(*x) + 1/(1 + sum(x)), m=3, cls='I')
    x = X(4); L['II1'] = dict(x=x, F=sp.sqrt(sum(v**2 for v in x)), m=1, cls='II')            # px,py,pz,m
    x = X(3); L['II2'] = dict(x=x, F=x[0]*x[1]/x[2], m=1, cls='II')                           # P,V,N
    x = X(3); L['II3'] = dict(x=x, F=x[0]*x[1]/x[2]**2, m=1, cls='II')                        # m1,m2,r
    x = X(4); L['III1'] = dict(x=x, F=x[0]*x[1]**2/2 + x[0]*x[2]*x[3], m=None, cls='III')     # m,v,g,h
    x = X(4); L['III2'] = dict(x=x, F=-x[0]*x[1]/x[2] + x[3]**2/(2*x[1]*x[2]**2), m=None, cls='III')  # M,m,r,L
    x = X(4); L['III3'] = dict(x=x, F=sp.sqrt(x[0]**2 + x[1]**2) + sp.sqrt(x[2]**2 + x[3]**2), m=None, cls='III')
    x = X(3); L['III4'] = dict(x=x, F=4*x[0]*((x[1]/x[2])**12 - (x[1]/x[2])**6), m=None, cls='III')   # eps,s,r
    x = X(5); P = lambda c: sp.Mul(*[v + c*v**2 for v in x])
    L['IV1'] = dict(x=x, F=P(0) + 12*P(0)**2 + 4*P(1) - 2*P(2), m=3, cls='IV')
    # Amplitude scan of the square-root node of I1: same network up to the outer scale.
    x = X(4)
    for a in (3, 10, 30):
        L['I1a%d' % a] = dict(x=x, F=a*sp.sqrt(sum(v**2 for v in x)) + sp.Mul(*x), m=2, cls='I-diag')
    return L
