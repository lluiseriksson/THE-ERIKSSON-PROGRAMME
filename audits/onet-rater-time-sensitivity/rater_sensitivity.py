"""An alternative linkage implementation and sharp differential time-error thresholds."""
import csv,hashlib,json,io,itertools,math,unicodedata
from collections import defaultdict,Counter
from fractions import Fraction
from pathlib import Path
import requests,openpyxl
from tasknet_raters import SOURCES
Q=Fraction

def must(x,m):
    if not x:raise ValueError(m)

def content(source):
    uri,size,oid=SOURCES[source]
    resp=requests.get(uri,timeout=60);resp.raise_for_status();b=resp.content
    must(len(b)==size and hashlib.sha1(b'blob '+str(size).encode()+b'\0'+b).hexdigest()==oid,'input mismatch')
    return b

def label_text(t):return ' '.join(unicodedata.normalize('NFKC',t).casefold().split())
def radius(row,prior):
    n=len(row);weights=[r[0] for r in row];unit=math.lcm(*(x.denominator for x in weights))
    g=[int(a*unit) for a in weights];total=sum(g);d=[r[1] for r in row];unknown=[i for i,z in enumerate(d) if z is None]
    must(len(unknown)<=12,'Too many unknowns for enumerative proof')
    initial=[];sgn={'positive':1,'negative':-1}.get(prior['sign'])
    gates=[];all_corner=0
    for assignment in itertools.product((-1,1),repeat=len(unknown)):
        v=d.copy()
        for i,a in zip(unknown,assignment):v[i]=a
        t=sum(v);z=[(n*y-t)*w for y,w in zip(v,g)];initial.append(Q(sum(z),n*total));all_corner+=1
        if sgn:
            inc=sum(x for h in z if (x:=sgn*h)>0);dec=-sum(x for h in z if (x:=sgn*h)<0)
            must(inc>dec,'wrong verified sign')
            if dec:gates.append((Q(inc,dec),assignment))
    must(min(initial)==Q(prior['lo']) and max(initial)==Q(prior['hi']),'first-stage contrast bounds differ')
    crit=min(gates) if gates else None
    return dict(sign=prior['sign'],corners=all_corner,critical_ratio=str(crit[0]) if crit else None,
                unbounded=bool(sgn and crit is None),limiting_unknown_assignment=list(crit[1]) if crit else None)

def analyze():
    prior=json.loads(Path('linkage.json').read_text());data={s:content(s) for s in SOURCES}
    must(prior['input_sha256']=={k:hashlib.sha256(v).hexdigest() for k,v in data.items()},'source revision')
    by_full=defaultdict(set)
    for r in csv.DictReader(io.StringIO(data['labels'].decode('utf-8-sig')),delimiter='\t'):
        if not r['Task ID'].strip() or not r['O*NET-SOC Code'].strip():continue
        h,g=r['human_exposure_agg'],r['gpt4_exposure'];must({h,g}<={'E0','E1','E2'},'review a new label')
        by_full[str(r['O*NET-SOC Code']).strip(),Q(r['Task ID']),label_text(r['Task'])].add(int(h=='E1')-int(g=='E1'))
    book=openpyxl.load_workbook(io.BytesIO(data['times']),read_only=True,data_only=True)
    it=iter(book.active.values);hdr=next(it);col=next(i for i,v in enumerate(hdr) if str(v).startswith('Time spent per day'))
    I=[hdr.index(x) for x in ['Occupation ID','Task ID','Task Name']]
    groups=defaultdict(list);seen=set()
    for line in it:
        if not line[I[0]]:continue
        soc=str(line[I[0]]).strip();task=Q(str(line[I[1]]));text=label_text(line[I[2]])
        must((soc,task) not in seen,'duplicate time task');seen.add((soc,task))
        pair=by_full.get((soc,task,text),set());must(len(pair)<=1,'conflicting labels')
        groups[soc].append((Q(str(line[col])),next(iter(pair)) if pair else None))
    must(set(groups)==set(prior['details']),'occupation coverage')
    out={k:radius(v,prior['details'][k]) for k,v in groups.items()}
    breakdown={}
    for gate in (Q(1),Q(5,4),Q(3,2),Q(2),Q(3)):
        breakdown[str(gate)]=dict(Counter(v['sign'] for v in out.values() if v['unbounded'] or v['critical_ratio'] and Q(v['critical_ratio'])>gate))
    print(json.dumps(dict(input_sha256=prior['input_sha256'],occupations=len(out),assignments=sum(v['corners'] for v in out.values()),strict_signs_retained=breakdown,details=out),indent=2))

if __name__=='__main__':analyze()