import requests,pathlib as p,concurrent.futures as cf
def get(x):
 s,n=x
 url='https://math.mit.edu/~drew/'+s+'/exports/'+n+'.solution.ndjson.zst'
 with requests.get(url,stream=True,timeout=100) as r:
  r.raise_for_status()
  with open(n+'.zst','wb') as f:
   for k in r.iter_content(1024*512): f.write(k)
 print(n,p.Path(n+'.zst').stat().st_size)
with cf.ThreadPoolExecutor(2) as ex:list(ex.map(get,[('schanuel','FourExponentials'),('leopoldt','HoffmanBasis')]))
