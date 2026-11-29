"""Inspect the e=7 tree using only integer arithmetic and certified exclusions."""
from functools import lru_cache
from itertools import combinations
from math import prod
import argparse
from collections import Counter

LOCKED=frozenset((11,23,43,137,257,547))
TWO=1<<262

@lru_cache(None)
def passes(n):
    if n in LOCKED or n<=3:return False
    for d in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        if n%d==0:return n==d
    for b in (2,3,5):
        if pow(b,n-1,n)!=1:return False
    return True

def options(endpoints,r,cap):
    odds=[(1,(),0)]
    for q in endpoints:
        odds.extend([(d*q,C+(q,),j) for d,C,j in odds if 2*d*q<=cap+1])
    return [(d*3**j,C,j) for d,C,_ in odds for j in range(r+1) if 2*d*3**j<=cap+1]

def run(banned=frozenset(), required=frozenset(), visitlim=1500000, caplim=10**30):
    stats=Counter();maxcap=0;deep=0;first=None
    def rec(r,E,u,low,path):
        nonlocal maxcap,deep,first
        stats["states"]+=1;deep=max(deep,len(path))
        if stats["states"]>visitlim:raise ValueError("node limit")
        K=3**r*prod(E); A=(1<<u)
        if 514*K<=A:stats['above']+=1;return
        denom=514*K*TWO-A*(TWO+1)
        if denom<=0:raise ValueError(("tiny",path))
        count=2*r+2*len(E)+4
        cap=(514*K*TWO*count)//denom-1
        maxcap=max(maxcap,cap)
        if cap>caplim:
            stats['limit']+=1
            if first is None:first=path
            return
        need=min(required-set(path),default=cap)
        cap=min(cap,need)
        for d,C,j in options(E,r,cap):
            k=max(1,((low+1)//d).bit_length())
            t=d<<k
            while t<=cap+1:
                y=t-1
                if y not in banned and passes(y):
                    newE=tuple(q for q in E if q not in C)+(y,)
                    rec(r-j,newE,u+k,y,path+(y,))
                t*=2;k+=1
    rec(3,(),13,3,())
    return dict(stats),maxcap,deep,first
if __name__ == "__main__":
    stats, largest, depth, unresolved = run()
    if unresolved or stats.get("limit") or stats.get("states") != 441379 or depth != 39:
        raise SystemExit(f"Unexpected or incomplete result: {stats}, {largest}, {depth}, {unresolved}")
    print(f"Exhausted {stats['states']} states; maximum depth {depth}; largest cap {largest}.")
