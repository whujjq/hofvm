# P_2 Lagrange 基对偶性数值验证
nodes = [(0,0),(1,0),(0,1),(0.5,0),(0.5,0.5),(0,0.5)]
def ell(j, x, y):
    l0 = 1-x-y; l1 = x; l2 = y
    return [
        l0*(2*l0-1), l1*(2*l1-1), l2*(2*l2-1),
        4*l0*l1, 4*l1*l2, 4*l2*l0
    ][j]
ok = True
for i,(xi,yi) in enumerate(nodes):
    row = [round(ell(j,xi,yi),6) for j in range(6)]
    expect = [1.0 if j==i else 0.0 for j in range(6)]
    match = all(abs(a-b)<1e-9 for a,b in zip(row,expect))
    ok = ok and match
    print(f"node {i} {(xi,yi)}: {row}  expect {expect}  {'OK' if match else 'BAD'}")
print("DUAL BASIS", "OK" if ok else "BAD")
