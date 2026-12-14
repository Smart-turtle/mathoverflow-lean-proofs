import zstandard as z,hashlib
for f in ['FourExponentials','HoffmanBasis']:
 h=hashlib.sha256()
 with open(f+'.ndjson','wb') as out,z.ZstdDecompressor().stream_reader(open(f+'.zst','rb')) as r:
  while b:=r.read(4194304):out.write(b);h.update(b)
  print(f,out.tell(),h.hexdigest(),flush=True)
