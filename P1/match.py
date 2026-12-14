from pathlib import Path
import sys
for n,f in [('361461','Mo361461'),('510844','LogSine510844')]:
 orig=Path(sys.argv[1],f'mo-{n}.lean').read_text(encoding='utf-8-sig')
 src=Path('verified',f+'.lean').read_text(encoding='utf-8-sig')
 ns=f'OMA.S_mo_{n}'
 if 'def IsPerfectPower' in orig:
  assert orig.split('def IsPerfectPower')[1].split('theorem main')[0].strip() == src.split('def IsPerfectPower')[1].split('private lemma')[0].strip()
 prop=orig.split('theorem main :')[1].split(':= by')[0].strip()
 target=src.split('main :')[1].split(':= by')[0].strip()
 print(n,prop.split()==target.split())
 p=Path('verified',f+'.lean')
 if 'theorem checkOriginal' not in src:
  p.write_text(src+f'\nnamespace {ns}\ntheorem checkOriginal :\n    {prop} := OMA.solution\n#print axioms checkOriginal\nend {ns}\n',encoding='utf8')

