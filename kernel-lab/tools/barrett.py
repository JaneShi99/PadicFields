"""Barrett's quotient modulo a monic polynomial is exact: random tests over Z/M."""
import random
def pmul(a,b,M):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%M
    return r
def pdivmod(a,chi,M):  # chi monic, low-first
    a=a[:]; n=len(chi)-1; q=[0]*max(1,len(a)-n)
    for k in range(len(a)-1,n-1,-1):
        c=a[k]%M; q[k-n]=c
        for i in range(n+1): a[k-n+i]=(a[k-n+i]-c*chi[i])%M
    return q,[x%M for x in a[:n]]
for trial in range(2000):
    M=random.choice([2**12,3**8,5**6,7**6]); n=random.randint(2,22)
    chi=[random.randrange(M) for _ in range(n)]+[1]
    mu,_=pdivmod([0]*(2*n-2)+[1],chi,M)        # floor(X^(2n-2)/chi), degree n-2
    a=[random.randrange(M) for _ in range(2*n-1)]
    q,r=pdivmod(a,chi,M)
    hi=a[n:]                                    # floor(a/X^n)
    prod=pmul(hi,mu,M)
    qb=prod[n-2:]                               # floor(./X^(n-2))
    qb=(qb+[0]*len(q))[:len(q)]
    assert qb==q,(n,M)
print("Barrett quotient exact on 2000 random cases")
