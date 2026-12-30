"""Independent finite checks of the distributed grid reduction.

With two labels every instance in this census is resolved by a periodic
2x2 witness or the absence of even a 3x3 open patch. No cutoff is assumed
for larger alphabets.
"""
from itertools import product
from distributed import Task, Trial, Scope, Witness, explore, solve, refutes

def grid(alphabet, horizontal, vertical):
    def tick(name, e, right_only, y):
        ports = (None if right_only else e, e)
        return Trial(name,ports,{(None if right_only else "ok","ok"):(y,)})
    def query(pairs):
        return Trial("Query",("Q","Q"), {ab:("done",) for ab in pairs})
    diagonal = [(a,a) for a in alphabet]
    rows = {
        "x": (tick("common X","X",False,"x"),
              Trial("switch",(None,None),{(None,None):("y",)}),
              tick("extra X","X",True,"horizontal")),
        "y": (tick("common Y","Y",False,"y"),
              query(diagonal),tick("extra Y","Y",True,"vertical")),
        "horizontal": (tick("common Y","Y",False,"horizontal"),query(horizontal)),
        "vertical": (query(vertical),),
        "done": ()}
    return Task((("x",("entry","entry")),),rows,dict.fromkeys(rows,("","")),
                (("ok",*alphabet),)*2,(frozenset(["ok"]),)*2)


def realize(g, word, p, q):
    """Synthesize two finite local tables directly from a torus, then replay."""
    cells = {}
    for i in range(2):
        cells["entry",i,"entry"] = 0
        for x,y in product(range(p),range(q)):
            s = q*x+y
            cells["mode",i,s] = ""
            cells["decision",i,s,"X"] = "ok",q*((x+1)%p)+y
            cells["decision",i,s,"Y"] = "ok",q*x+(y+1)%q
            cells["decision",i,s,"Q"] = word[s],s
    if not isinstance(explore(g,Scope((p*q,p*q)),cells),Witness):
        raise AssertionError((p,q,word))


def shapes(alphabet,n,wrap):
    for w in product(alphabet,repeat=n*n):
        h,v = set(),set()
        for x,y in product(range(n),repeat=2):
            a = w[x*n+y]
            if wrap or x+1<n:
                h.add((a,w[((x+1)%n)*n+y]))
            if wrap or y+1<n:
                v.add((a,w[x*n+(y+1)%n]))
        yield w,h,v


def checks():
    alphabet = ("A","B")
    pairs = list(product(alphabet,repeat=2))
    relations = [{a for i,a in enumerate(pairs) if mask & (1<<i)} for mask in range(16)]
    tori, patches = list(shapes(alphabet,2,True)),list(shapes(alphabet,3,False))
    yes = 0
    for H,V in product(relations,repeat=2):
        g = grid(alphabet,H,V)
        tile = next((w for w,h,v in tori if h <= H and v <= V),None)
        possible = any(h <= H and v <= V for _,h,v in patches)
        if possible != (tile is not None):
            raise AssertionError(("unresolved at this cutoff",H,V))
        if possible:
            realize(g,tile,2,2)
            yes += 1
        # The independent one-row solver must agree with the loop criterion.
        scope = Scope((1,1))
        result = solve(g,scope)
        single = any((a,a) in H & V for a in alphabet)
        if isinstance(result,Witness) != single or (not single and not refutes(g,scope,result)):
            raise AssertionError((H,V,result))
    print(f"Grid: {yes} two-label systems have a 2 by 2 torus, {256-yes} lack a 3 by 3 patch.")
    # Distinct coordinates modulo 2 and 3 require more than a two-by-two cycle.
    xy = [(i,j) for i in range(2) for j in range(3)]
    def label(i,j):
        return f"{i%2}.{j%3}"
    six = tuple(label(i,j) for i,j in xy)
    H = {(label(i,j),label(i+1,j)) for i,j in xy}
    V = {(label(i,j),label(i,j+1)) for i,j in xy}
    realize(grid(six,H,V),six,2,3)
    print("Grid: the six-label modular example accepts the 2 by 3 controller.")


if __name__ == "__main__":
    checks()
