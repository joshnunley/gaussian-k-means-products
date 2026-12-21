"""Check the companion's table, coefficient conventions and required tests.
Run in a scratch directory after the unmodified C++ and integer checks. No network.
"""
import io
import re
import runpy
from contextlib import redirect_stdout
from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path

if not __debug__:
    raise ValueError("Assertions required")
root = Path(__file__).resolve().parent
stream = io.StringIO()
with redirect_stdout(stream):
    env = runpy.run_path(str(root / "certifygap.py"))
assert stream.getvalue() == Path("python.log").read_text()
tex = (root / "table.txt").read_text()
cpp = (root / "gapcheck.cpp").read_text()
table = env["table"]
S, J = env["S"], env["J"]
assert S == 10**68
e = F(1, 10**6)
def parse_table(tex):
    rows = re.findall(r"(?m)^[ \t]*([5-8])&((?:\.\d{6}&){4}\.\d{6})(?:\\\\)?[ \t]*$", tex)
    assert [k for k, _ in rows] == list("5678")
    a = [[F(z) for z in row.split("&")] for _, row in rows]
    b = [[F(z) for z in row.split(",")] for row in
         re.findall(r"\{((?:\.\d{6},){4}\.\d{6})\}", cpp)]
    assert a == b == [[x*e for x in row] for row in table]
    return a
rows = parse_table(tex)
try:
    parse_table(tex.replace("5&.422652", "5&.422653"))
except AssertionError:
    print("PASS rejected one-unit TeX alteration (in memory)")
else:
    raise AssertionError("negative test")
def bounds(x):
    return F(x.l,S), F(x.h,S)
def floor12(x):
    i = (x*10**12)//1
    return f"{i//10**12}.{i%10**12:012d}"
assert env["N"] == 1024
assert [j for _,j in env["vals"]] == list(range(1024))
angle, cell = min(env["vals"])
assert F(angle,S) > F(".0108")
print("Angular lower",floor12(F(angle,S)), "cell", cell, "zero-based")
assert set(J) == {(k,p) for k in range(4,19) for p in range(2,min(6,k)+1)}
lines = Path("cpp.log").read_text().splitlines()
assert len(lines)==15 and lines[0].startswith("Four centers.")
mins = []
for k, line in enumerate(lines[1:], 5):
    assert int(re.match(r"k =\s*(\d+)\.", line)[1]) == k
    c = [(F(x),F(y)) for x,y in re.findall(r"\[([^,]+),([^\]]+)\]", line)]
    b = k*(k-1)*J[k,2]
    r = (k-2)*J[k,3]/(2*J[k,2])
    h = k*b*b/(k-1)**2
    alpha = k*r*r/(2*(k-2))
    check = [h,alpha]
    if k<9:
        check += [env["sumsq"](k,d)/h for d in range(1,6)]
        row = rows[k-5]
        expected = [*row[:2],F(1),*row[1:]]
        for (l,u), val, target in zip(c,check,expected,strict=True):
            a,z = bounds(val)
            assert target-e < min(l,a) <= max(u,z) < target+e
    else:
        mins.append(bounds(h+alpha)[0])
        assert c[0][0]+c[1][0]>F("1.021")
    for (l,u), val in zip(c,check,strict=True):
        a,z = bounds(val)
        assert l<=a<=z<=u, (k,l,u,a,z)
    if k==18:
        assert bounds(r)[0]>F("1.426") and F("1.426")**2 / 2 > 1
        print("k=18 ratio lower",floor12(bounds(r)[0]))
assert min(mins)>F("1.021") and len(mins)==10
print("9..18 h0+alpha lower",floor12(min(mins)))
print("PASS 5..18 all printed C++ intervals contain the full fixed-point enclosures")
# Bernstein coefficients by one formula for the monomial q^i on [L,R]:
# expand (L(1-t)+Rt)^i and elevate each term to a common degree n.
def bernstein_lower(poly,L,R):
    n = len(poly)-1
    def beta(i,j):
        return sum(F(comb(i,k)*comb(n-i,j-k),comb(n,j))*L**(i-k)*R**k
                   for k in range(min(j,i)+1))
    ordinates = [sum(x*beta(i,j) for i,x in enumerate(poly)) for j in range(n+1)]
    # Expand sum b_j choose(n,j)t^j(1-t)^(n-j) back into powers.
    # Match poly(L+(R-L)t) coefficient by coefficient. These are the
    # witnesses in FiveCenters.enclosed, against the lower polynomial.
    for i in range(n+1):
        actual = sum(ordinates[j]*comb(n,j)*comb(n-j,i-j)*(-1)**(i-j)
                     for j in range(i+1))
        expected = sum(poly[j]*comb(j,i)*L**(j-i)*(R-L)**i for j in range(i,n+1))
        assert actual == expected
    print("enclosed", L, R, "n", n, "ordinates", *ordinates)
    return min(ordinates)

for k, row in enumerate(rows,5):
    ell = 4 if k<8 else 5
    h = row[0]
    lo = [F(1)]+[x-e for x in row[1:]]
    hi = [F(1)]+[x+e for x in row[1:]]
    assert min(lo)>0 and max(hi[1:])<1 and lo[1]**2>hi[2]
    p, q = [[(ell-i)*a[i] for i in range(ell)]+[0,0] for a in (lo,hi)]
    top = min((ell+1)*x-x*x-sum(q) for x in (1/(h-e),1/(h+e)))
    # The constant and linear coefficients cancel symbolically. Bound only the rest.
    g = [2*lo[1]*p[i+1]-q[i+2]-hi[1]**2*q[i] for i in range(ell)]
    geo = bernstein_lower(g,F(0),F(".9") if k==5 else F(1))
    assert top > F(".015") and geo > F(".005")
    print("k",k,"endpoint",floor12(top),"geometric",floor12(geo))
    if k==5:
        # U(A4,q) = sum_{i=0}^4 (i+1)a_i q^i - A4^2
        v = [(i+1)*a for i,a in enumerate(lo)]+[F(0)]*4
        for i,x in enumerate(hi):
            for j,y in enumerate(hi):
                v[i+j] -= x*y
        alt = bernstein_lower(v,F(".9"),F(1))
        assert alt>F(".059")
        print("k 5 alternative",floor12(alt))
# Rational checks of numerical budgets. The underlying inequalities are analytic inputs.
def exp_lower(x):
    return sum(F(x)**i/factorial(i) for i in range(201))
def tiny(n):
    return F(1,10**n)
assert 16*F(1,101*5**101)+4*F(1,101*239**101) < tiny(67)
assert F(2**46, factorial(46)) < tiny(42)
assert F(".34")**51/(1-F(".34")**2)<tiny(22)
assert F(1,factorial(61)) < tiny(65)
assert F(2*100**301,prod(range(1,604,2))) < tiny(65)
strip = max(F("1.65")*F(".66")**(p-1)*F("1.66")**(k-p) for k,p in J)
assert strip < 10**4
fourier = 2*10**4/(exp_lower(32*F("3.14"))-1)
gridtail = 1/(exp_lower(100)*20*F("3.14"))
assert fourier<tiny(38) and fourier+gridtail<tiny(36)
assert 18*F(".66")*F("1.66")**17*15**2 < 10**8
assert F(".66")*F("1.66")**7*15**5 < 10**8
taylor = 20*10**8*F(1,16)**19/(1-F(1,16))
tail = 4*F(".4")*(10**4+4*10**2+8)/exp_lower(50)
assert taylor + tail < 3*tiny(14)
assert F(".4")/exp_lower(F("8.9")**2/2)<3*tiny(18)
assert F(4,25*26)<F(".007") and F(40,256*15) < F(".02")
assert F("8.9")**2/243 < F(1,2)
print("PASS exact remainder budget inequalities, full decimal boxes and Bernstein checks")
