"""Exact check of the identity in the remark "Why n = 3 fails" (Hessian appendix), for symbolic e_1, e_2, e_3:
prod x_p + prod (x_p + e_p) = (1/5) prod (x_p + 2 e_p) + (9/5) prod (x_p + e_p/3) - (2/3) e_1 e_2 e_3."""
import sympy as sp
x = sp.symbols('x1:4'); e = sp.symbols('e1:4', positive=True); R = sp.Rational
lhs = sp.prod(x) + sp.prod([a + b for a, b in zip(x, e)])
rhs = R(1, 5) * sp.prod([a + 2 * b for a, b in zip(x, e)]) + R(9, 5) * sp.prod([a + b / 3 for a, b in zip(x, e)]) - R(2, 3) * sp.prod(e)
d = sp.expand(lhs - rhs); print('sympy', sp.__version__, '| lhs - rhs =', d, '|', 'PASS' if d == 0 else 'FAIL')
