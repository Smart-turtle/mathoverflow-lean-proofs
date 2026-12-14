import tarfile,re,json
table={}
with tarfile.open('math.tar.gz','r|gz') as t:
 for f in t:
  if not f.isfile() or '/lean/OAI/' not in f.name or not f.name.endswith('.lean'):continue
  name=f.name.split('/lean/')[1][:-5].replace('/','.')
  b=t.extractfile(f).read()
  table[name]=[len(b),[x.decode() for x in re.findall(rb'^(?:public +)?import +(?:all +)?(OAI[.][^\s]+)',b,re.M)]]
json.dump(table,open('graph.json','w'))
print(len(table))
