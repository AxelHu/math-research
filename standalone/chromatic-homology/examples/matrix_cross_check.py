from pathlib import Path
import sympy
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form
from chromatic_slice import graph_samples
print("SymPy", sympy.__version__)
for tag, _, _, _, _, expected in graph_samples():
    with (Path(tag+".mtx")).open() as inp:
        assert next(inp).strip()=="%%MatrixMarket matrix coordinate integer general"
        u,v,t=map(int,next(inp).split())
        data=[[0]*v for _ in range(u)]
        for _ in range(t):
            i,j,x=map(int,next(inp).split())
            data[i-1][j-1]+=x
    diag=smith_normal_form(Matrix(data),domain=ZZ).diagonal()
    ds=[abs(x) for x in diag if x]
    assert (u-len(ds),[x for x in ds if x>1])==expected
    print(tag, u, v, ds.count(1), expected)
