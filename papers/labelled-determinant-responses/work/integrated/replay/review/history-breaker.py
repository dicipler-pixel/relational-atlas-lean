"""Independent audit of the 249 routes using direct signed relations and width invariance."""
import json,sys,types
from pathlib import Path
from collections import Counter
words=json.loads(Path('../geometry/braids.json').read_text())
records=json.loads(Path('replay/history/paths.json').read_text())
assert records.keys()==words.keys()
counts=Counter()
for name,word in words.items():
 r=records[name]
 v=[(-a if j in r['changes'] else a) for j,a in enumerate(word)]
 assert len(set(r['changes']))==len(r['changes'])
 def width():return max(map(abs,v),default=0)+1
 def s(a):return a//abs(a)
 n=width()
 for x,op in r['route']:
  assert n==width() and 0<=x<len(v)
  aidx=min(range(len(v)),key=lambda i:v[i:]+v[:i])
  j=(aidx+x)%len(v)
  v=v[j:]+v[:j]
  a=v[0]
  if op=='end':
   assert abs(a) in [1,n-1] and abs(a) not in list(map(abs,v[1:]))
   v=[e-s(e) if abs(a)==1 else e for e in v[1:]]
   n-=1
  elif op=='commute':
   assert abs(abs(v[1])-abs(v[0]))>1
   v[:2]=reversed(v[:2])
  elif op=='cancel':
   assert v[1]==-a
   v=v[2:]
  else:
   assert op=='braid'
   b,c=v[1:3]
   assert abs(c)==abs(a) and abs(abs(b)-abs(a))==1
   assert tuple(map(s,v[:3])) in ((1,1,1),(-1,-1,-1),(-1,1,1),(-1,-1,1),(1,1,-1),(1,-1,-1))
   v[:3]=[s(c)*abs(b),s(b)*abs(a),s(a)*abs(b)]
  counts[op]+=1
 assert not v and n==1
print(len(words),sum(counts.values()),counts)
