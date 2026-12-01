#!/usr/bin/env python3
"""Exact finite algebra check for the proposed AB(C[S3],inverse) counterexample.
This verifies algebra hypotheses and eigenbases; internal bubble cancellation
is the separate cup/cap calculation in counterexamples-notes.md.
"""
from itertools import permutations,product
from fractions import Fraction as F
import json
G=list(permutations(range(3)));idx={g:i for i,g in enumerate(G)}
def mul(g,h):return tuple(g[h[i]] for i in range(3))
def inv(g):return tuple(g.index(i) for i in range(3))
def perm(cycle):
 p=list(range(3))
 for i,x in enumerate(cycle):p[x-1]=cycle[(i+1)%len(cycle)]-1
 return tuple(p)
e=tuple(range(3));t=perm((1,2));u=perm((2,3));v=perm((1,3));h=perm((1,2,3))
def basis(g):return tuple(F(i==idx[g]) for i in range(6))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def sub(a,b):return add(a,neg(b))
def amul(a,b):
 out=[F(0)]*6
 for g in G:
  for k in G:out[idx[mul(g,k)]]+=a[idx[g]]*b[idx[k]]
 return tuple(out)
def star(a):return tuple(a[idx[inv(g)]] for g in G)
def tr(a):return a[idx[e]]
def rank(columns):
 rows=[list(r) for r in zip(*columns)];r=0
 for j in range(len(columns)):
  p=next((i for i in range(r,len(rows)) if rows[i][j]),None)
  if p is None:continue
  rows[r],rows[p]=rows[p],rows[r];c=rows[r][j];rows[r]=[z/c for z in rows[r]]
  for i in range(len(rows)):
   if i!=r:
    c=rows[i][j];rows[i]=[x-c*y for x,y in zip(rows[i],rows[r])]
  r+=1
 return r
for g,k,l in product(G,repeat=3):assert mul(mul(g,k),l)==mul(g,mul(k,l))
for g,k in product(G,repeat=2):
 assert tr(amul(basis(g),basis(k)))==tr(amul(basis(k),basis(g)))
 assert star(amul(basis(g),basis(k)))==amul(star(basis(k)),star(basis(g)))
 assert tr(amul(basis(g),basis(inv(k))))==int(g==k)
for g in G:assert star(star(basis(g)))==basis(g) and tr(star(basis(g)))==tr(basis(g))
a=sub(basis(t),basis(u))
Bplus=[basis(e),basis(u),basis(v),a,add(basis(h),basis(inv(h)))]
Bminus=[sub(basis(h),basis(inv(h)))]
assert all(star(b)==b for b in Bplus)
assert all(star(b)==neg(b) for b in Bminus)
assert rank(Bplus)==5 and rank(Bminus)==1 and rank(Bplus+Bminus)==6
x=mul(t,inv(h));y=h
assert mul(x,y)==t and mul(y,x)==u
assert amul(basis(x),basis(y))!=amul(basis(y),basis(x))
assert sub(amul(basis(x),basis(y)),amul(basis(y),basis(x)))==a
out={'field':'C (all checks rational coefficients)','group':'S3','purely_even':True,
 'order':len(G),'trace':'coefficient of identity','involution':'C-linear group inversion',
 'Frobenius_trace_dual_pairing':'tau(g h^-1)=delta_g,h verified for all g,h',
 'symmetric_trace':True,'compatible_anti_involution':True,
 'Bplus':['1','(23)','(13)','(12)-(23)','(123)+(132)'],
 'Bminus':['(123)-(132)'],'eigenbasis_ranks':[5,1,6],
 'a':'(12)-(23)','x':'(12)(132)','y':'(123)','xy':'(12)','yx':'(23)',
 'commutator_equals_a':True,'a_is_nonzero':True,
 'category_step':'cap/cup token duality proves B(xy)=B(yx) inside presented category; hence B(a)=0. Not inferred from this finite algebra test.'}
open('/tmp/lts-next-problem-20261202/s3-counterexample-check.json','w').write(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
