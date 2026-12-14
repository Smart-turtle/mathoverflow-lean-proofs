import json
g=json.load(open('graph.json'))
for end in ['Exponential.FourExponentials','MixedTate.HoffmanBasis']:
 seen=set()
 todo=['OAI.NumberTheory.Transcendence.'+end]
 missing=set()
 while todo:
  n=todo.pop()
  if n in seen:continue
  if n not in g:missing.add(n);continue
  seen.add(n)
  todo+=g[n][1]
 print(end,len(seen),sum(g[n][0] for n in seen),len(missing),sorted(missing)[:2])
 open(end+'.txt','w').write('\n'.join(sorted(seen)))
