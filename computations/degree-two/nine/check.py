"""Integer-only checker for the structural restrictions in README.md."""
from collections import Counter
from functools import cache
import json
from pathlib import Path
from runpy import run_path

here=Path(__file__).resolve().parent
spec=run_path(str(here/'cases.py'))
cases,key=spec['cases'],spec['key']
completions,singletons=spec['completions'],spec['singletons']


def law(line,D):
    result=[]
    for entry in line.split():
        weight,digits=entry.split(':')
        weight=int(weight)
        assert weight>0 and len(digits)%2==0
        edges=set()
        for p in range(0,len(digits),2):
            i,j=int(digits[p],16),int(digits[p+1],16)
            assert 0<=i<j<len(D)
            edges.add((1<<i)|(1<<j))
        for i,t in enumerate(D):
            assert sum(e>>i&1 for e in edges)<=len(t)
        result.append((weight,tuple(edges)))
    assert result
    return result


def check(case,line):
    k,E,D,exclude=case
    weights=law(line,D)
    swaps=singletons(D,exclude)
    assert len({i for p in swaps for i in p})==2*len(swaps)
    total=sum(w for w,M in weights)

    @cache
    def survives(S):
        return sum(w for w,M in weights if all(e&S!=e for e in M))

    checked=0
    for S,c in completions(case):
        images=[S]
        for i,j in swaps:
            mask=(1<<i)|(1<<j)
            if (S&mask) not in (0,mask):
                images+=[T^mask for T in images]
        assert 2**k*sum(map(survives,images))<=c*total*len(images), (case,S)
        checked+=1
    return checked


def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    data=json.loads((here/'moves.json').read_text())
    totals=[]
    for kind in spec['KINDS']:
        n=skipped=demands=0
        for case,left in cases(kind):
            if left:
                skipped+=1
                continue
            name=key(kind,case)
            demands+=check(case,data.pop(name))
            n+=1
        totals.append((n,skipped))
        print(kind,'proved',n,'set aside',skipped,'subset tests',demands)
    assert not data
    assert totals==[(3,0),(15,0),(8,3),(69,3),(61,5),(9,2),(13,0)]
    print('PASS')

if __name__=='__main__':
    main()

