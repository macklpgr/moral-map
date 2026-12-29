"""A concrete loop of worlds for every clash in either map, with every step checked.

Example readings used in the pictures: a superb life is 5, barely good is 1 to 3, a mildly bad life is -1 or -2, a terrible life is -4.
N: one superb life falling to 3 pays for raising one person one step. Q: one superb life is not beaten by any crowd at 3 or below.
V: the same with one life at -1 added to the crowd. W: one life at -4 is no better than any crowd at -2 or above. O: the life is at -4.
A loop is a list of steps climbing from world to world; the last step is strict and returns to the first world."""
import json,os
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__))
def pop(*g):
    c=Counter()
    for n,x in g: c[x]+=n
    return +c
size=lambda p:sum(p.values()); tot=lambda p:sum(k*v for k,v in p.items())
def diff(a,b): return a-b,b-a
def ok(rule,hi,lo):
    """is 'hi at least as good as lo' (or better, for strict rules) an instance of the rule?"""
    up,dn=diff(hi,lo)          # what hi has that lo lacks, and the reverse
    r=rule[0]; bg='S' in rule[1:]; common=hi&lo
    if r=='M': return not dn and up and min(up)>0
    if r=='U': return not up and dn and min(dn)>0
    if r=='B': return not up and dn and max(dn)<0
    if r=='D': return up and dn and min(up)>0 and max(dn)<0
    if r=='O': return not up and dn[-4]>=1 and min((dn-Counter({-4:1})) or {1:1})>0
    if r=='X': return not up and not dn or (not dn and min(up)>0)
    if r=='P': return size(hi)==size(lo) and hi!=lo and all(a>=b for a,b in zip(sorted(hi.elements()),sorted(lo.elements())))
    if r=='E':
        H,L=(up,dn) if bg else (hi,lo)
        return size(H)==size(L) and len(H)==1 and tot(H)>tot(L)
    if r=='N' and 6 in hi:   # strict N, ceiling 5: one life falling from 6 to 5 pays for one step
        k=up[6]; bad=[x for x in up if x<0]
        return size(hi)==size(lo) and len(bad)==1 and dn==Counter({5:k+1}) and 5-bad[0]==k
    if r=='N':   # k superb fall to 3, others rise to 3 (or to -1), k steps in all
        k=up[5]; 
        if size(hi)!=size(lo) or any(x>=0 and x!=5 for x in up): return False
        raised=[x for x in up.elements() if x<0]; target=[x for x in dn.elements()]
        t3=dn[3]-k; rest=Counter(target); rest[3]-=k; rest=+rest
        ts=sorted(rest.elements()); rs=sorted(raised)
        return len(ts)==len(rs) and sum(ts)-sum(rs)==k and all(a<=b for a,b in zip(rs,ts))
    if r=='Q' and up and set(up)=={5} and len(dn)==1 and 2 in dn and size(up)>1:   # strict Q: any size of superb world, any larger crowd
        return size(dn)>=size(up)
    if r in 'QV':
        H,L=(up,dn)
        if H!=Counter({5:1}): return False
        if r=='V': 
            if L[-1]!=1: return False
            L=L-Counter({-1:1})
        return size(L)>0 and min(L)>=1 and max(L)<=3 and (bg or hi==H)
    if r=='W': return dn==Counter({-4:1}) and size(up)>0 and max(up)<=-1 and min(up)>=-3 and (bg or lo==dn)
STRICT='PEBX'
T=lambda n:(n,3)
L={}
def loop(name,*items):
    """items: world, rule, world, rule, ..., world; each rule says the later world is at least as good; closes with a strict step"""
    ws=[+pop(*i) for i in items[0::2]]; rs=items[1::2]
    assert ws[0]==ws[-1],name
    for i,r in enumerate(rs):
        assert ok(r,ws[i+1],ws[i]),(name,i,r,ws[i],ws[i+1])
    assert rs[-1][0] in STRICT and all(r[0] not in 'PEX' for r in rs[:-1]) ,name
    used=set(''.join(rs)); assert used==set(name),(name,used)
    L[name]=dict(worlds=[sorted(([v,k] for k,v in p.items()),key=lambda g:-g[1]) for p in ws[:-1]],rules=list(rs))
O_=[]
loop('EMQ',[(6,2)],'Q',[(1,5)],'M',[(1,5),(5,1)],'E',[(6,2)])
for s in 'PE':
    loop(s+'MU',[(1,2)],'U',O_,'M',[(1,1)],s,[(1,2)])
    loop(s+'NDU',[T(5)],'N',[(4,5),(1,-1)],'U',[(1,-1)],'D',[(5,1)],s,[T(5)])
    loop(s+'NDO',[T(13)],'N',[(11,5),(1,-1),(1,-4)],'O',[(1,-1)],'D',[(13,1)],s,[T(13)])
    loop(s+'NUW',[T(8)],'N',[(7,5),(1,-4)],'U',[(1,-4)],'W',[(8,-1)],s,[T(8)])
    loop(s+'NOW',[T(16)],'N',[(14,5),(2,-4)],'O',[(1,-4)],'W',[(16,-1)],s,[T(16)])
    loop(s+'NMO',[T(8)],'N',[(7,5),(1,-4)],'O',O_,'M',[(8,1)],s,[T(8)])
loop('UX',[(6,5)],'U',O_,'X',[(6,5)])
def loop2(name,*items):
    """same, but the strict step may be anywhere"""
    ws=[+pop(*i) for i in items[0::2]]; rs=items[1::2]
    assert ws[0]==ws[-1],name
    for i,r in enumerate(rs): assert ok(r,ws[i+1],ws[i]),(name,i,r,dict(ws[i]),dict(ws[i+1]))
    k=[i for i,r in enumerate(rs) if r[0] in STRICT]; assert k,name
    used=set(''.join(rs)); assert used==set(name),(name,used)
    j=k[-1]+1; W=ws[:-1]; R=list(rs); W=W[j:]+W[:j]; R=R[j:]+R[:j]      # rotate so the strict step closes the loop
    if j==len(ws)-1: W,R=ws[:-1],list(rs)
    L[name]=dict(worlds=[sorted(([v,x] for x,v in p.items()),key=lambda g:-g[1]) for p in W],rules=R)
loop2('NBDU',[(2,-1)],'B',[(1,-1)],'D',[T(10)],'N',[(8,5),(2,-1)],'U',[(2,-1)])
loop2('NBDO',[(2,-1)],'B',[(1,-1)],'D',[T(18)],'N',[(15,5),(2,-1),(1,-4)],'O',[(2,-1)])
loop2('NMBU',[(1,-1)],'B',O_,'M',[T(5)],'N',[(4,5),(1,-1)],'U',[(1,-1)])
loop2('NMBO',[(1,-1)],'B',O_,'M',[T(13)],'N',[(11,5),(1,-1),(1,-4)],'O',[(1,-1)])
loop2('NMOX',O_,'X',[(4,5)],'M',[(4,5),T(8)],'N',[(11,5),(1,-4)],'O',O_)
Y=(4,5)
loop2('SNDOX',[(1,-4)],'XS',[Y,(1,-4)],'D',[Y,T(16)],'N',[(18,5),(2,-4)],'O',[(1,-4)])
n=28; loop2('SENDV',[(9,5),(n,1)],'E',[(9+n,2)],'E',[T(9+n)],'N',[(4,5),T(n+4),(1,-1)],'VS',[(5,5),T(5)],'N',[(9,5),(1,-1)],'D',[(9,5),(n,1)])
n=16; loop2('SENDQ',[(5,5),(n,1)],'E',[(5+n,2)],'E',[T(5+n)],'QS',[(1,5),T(5)],'N',[(5,5),(1,-1)],'D',[(5,5),(n,1)])
n=16; loop2('SENMV',[(5,5),(n,1)],'E',[(5+n,2)],'E',[T(5+n)],'N',[(4,5),T(n),(1,-1)],'VS',[(5,5)],'M',[(5,5),(n,1)])
k=19; loop2('SENBW',[(3,5),(k,-2)],'E',[(3+k,-1)],'B',[(4,-1)],'ES',[T(3),(1,-1)],'N',[(3,5),(1,-4)],'WS',[(3,5),(k,-2)])
k=19; loop2('SENDW',[(3,5),(k,-2)],'E',[(3+k,-1)],'D',[T(3),(1,-1)],'N',[(3,5),(1,-4)],'WS',[(3,5),(k,-2)])
k=49; loop2('SENQW',[(8,5),(k,-2)],'E',[(8+k,-1)],'E',[T(8+k)],'QS',[(1,5),T(8)],'N',[(8,5),(1,-4)],'WS',[(8,5),(k,-2)])
k=73; loop2('SENVW',[(12,5),(k,-2)],'E',[(12+k,-1)],'E',[T(12+k)],'N',[(4,5),T(k+7),(1,-1)],'VS',[(5,5),T(8)],'N',[(12,5),(1,-4)],'WS',[(12,5),(k,-2)])
n=25; loop2('ENDQ',[(6,6),(n,1)],'E',[(6+n,2)],'Q',[(7,5)],'N',[(6,6),(1,-1)],'D',[(6,6),(n,1)])
loop2('NOX',O_,'X',[(10,5)],'N',[(9,6),(1,-4)],'O',O_)
O='SPENMBDQVUOWX'; L={''.join(sorted(k,key=O.index)):v for k,v in L.items()}
a,b=(json.load(open(os.path.join(HERE,'..','lean',f)))['clashes'] for f in ('map.json','strict.json'))
assert set(L)==set(a)|set(b),set(L)^(set(a)|set(b))
json.dump({k:L[k] for k in b},open(os.path.join(HERE,'loops.json'),'w'),separators=(',',':'))
print(len(L),'loops, every step checked:',len(a),'in the lenient map,',len(b),'in the strict map')
