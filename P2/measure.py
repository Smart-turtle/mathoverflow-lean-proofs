import pathlib,zstandard as z
for f in pathlib.Path('verified/OAI').rglob('*.olean'):
 b=f.read_bytes()
 print(f.name, 'bytes',len(b),'zstd level 9',len(z.ZstdCompressor(level=9).compress(b)))
