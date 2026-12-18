"""Python 3.9+, no dependencies. All scores scaled by L."""
from itertools import product
from functools import lru_cache

def audit(k,n,h):
    L = 2**max(0,n-2)
    C = k-h
    N = 2**n
    B = (k+3)*N-3
    T = 2*k+2 if n==1 else C+2*k+n+2
    Q = ['F']+list(range(n))+[(j,a) for j,a in product(range(k),range(2)) if j or not h or not a]
    def step(q,g,d):
        if q=='F': return (0,0),g^1,d
        if isinstance(q,int):
            if not d & (1<<q): return 'F',g,d+(1<<q)
            if q<n-1: return q+1,g,d-(1<<q)
        else:
            j,a=q
            b=a^((g>>j)&1)
            if j+1<k: return (j+1,b),g,d
            if b: return 0,g,d
    @lru_cache(None)
    def length(q,g,d):
        t=step(q,g,d)
        return 1+length(*t) if t else 0
    def scores(q,g,d):
        i=q if isinstance(q,int) else 0
        W=sum(((k+3)*2**b-1) for b in range(i,n) if d & (1<<b))
        low=B-W-(0 if q=='F' else (k+3)*2**i-2 if isinstance(q,int) else q[0]+1)
        even=bin(g).count('1')%2==0
        if n==1:
            inc=(k+1)*(1-d)+even
            fail=(k+1)*(1-d)
            flip=k+fail+even
            exact_inc,exact_flip=inc,flip
        else:
            p=L-1+sum(L-2**b for b in range(n-2) if d & (1<<b))+L*(d<2*L)
            fail=p-(L-1)
            flip=k*L+fail+even*((k+3)*L-1)
            inc=(k+1)*L+p+even*((k+3)*L-1)-(2**i-1)
            u=bin(d%(N//2)).count('1')
            exact_inc=2*k+3+n-1-i+bin(d%(1<<i)).count("1") if even else k+1+u
            exact_flip=k+even*(k+2+u)
        if q=='F': return low,flip,exact_flip
        if isinstance(q,int): return low,inc,exact_inc
        j,a=q
        ok=(a+bin(g>>j).count('1'))%2
        return low,(k-j)*L+(inc if ok else fail-L),k-j+(exact_inc if ok else -1)
    maxima=[0]*4
    minima=[B]*3
    for q in Q:
        values=[[],[],[]]
        for d,g in product(range(N),range(2**k)):
            s=scores(q,g,d)
            t=step(q,g,d)
            if t:
                assert all(x-y>=z for x,y,z in zip(s,scores(*t),(1,L,1))), (q,g,d,s,t,scores(*t))
            maxima=list(map(max,maxima,(*s,length(q,g,d))))
            minima=list(map(min,minima,s))
            for col,x in zip(values,s): col.append(x)
        # Boolean lattice inversion, coordinates g then d
        for col,r in zip(values,(1,k,k+1)):
            for b in range(n+k):
                for m in range(len(col)):
                    if m & (1<<b): col[m]-=col[m^(1<<b)]
            assert all(not x or bin(m).count('1')<=r for m,x in enumerate(col))
    assert minima==[0]*3
    assert maxima==[B,T*L+(L-1),T,T],maxima
    # Lower certificates using actual segments, no score formulas.
    def segment(d):
        s=((0,0),1,d)
        for a in range(1,k+n+3):
            t=step(*s)
            if not t:
                assert d==N-1
                return a-1
            if t[0]==(0,0):
                assert t[1:]==(0,d+1)
                return a
            s=t
        raise AssertionError
    assert 1+sum(map(segment,range(N)))==B
    if n>=2:
        assert sum(segment(d)-k-2 for d in range(L-1,2*L-1))==L-1
    print(k,n,h,B,T*L+L-1,L,T)

print('k n omitted low middle_numerator denominator actual_and_high')
for k,n in product(range(2,6),range(1,9)):
    for h in range(1+(k==3)): audit(k,n,h)
