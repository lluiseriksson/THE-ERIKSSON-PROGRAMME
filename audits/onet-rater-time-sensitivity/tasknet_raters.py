"""Evaluate the change in human-minus-model direct-exposure share under time weighting."""
from pathlib import Path
from collections import Counter,defaultdict
from fractions import Fraction as Q
from io import BytesIO,StringIO
import csv,hashlib,json,re,unicodedata
import requests,openpyxl

SOURCES={
 'times':('https://raw.githubusercontent.com/Stephanehk/Estimating-Time-Spent-On-Work/c71f6e551f3d41ea85bcd06010779308ce1bdece/task_time_share_estimates.xlsx',1565221,'7156ce02b824893da3da3c458d6a1ad23c3007f1'),
 'labels':('https://raw.githubusercontent.com/openai/GPTs-are-GPTs/0471612fef3cc22b74fb884d27bff9dbd3770582/data/full_labelset.tsv',3893248,'226e19b4082353b6fcf9e87cd416a815bd5ab66a')}
def need(v,msg):
    if not v:raise ValueError(msg)
def fetch(name):
    url,size,blob=SOURCES[name]
    resp=requests.get(url,timeout=60);resp.raise_for_status();raw=resp.content
    need(len(raw)==size and hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()==blob,'Pinned input differs: '+name)
    return raw
def norm(s):return ' '.join(unicodedata.normalize('NFKC',str(s)).casefold().split())
def key(occ,t):
    value=Q(str(t));need(value.denominator==1,'noninteger task id');return str(occ).strip(),int(value)
def labels(v):return {1} if v=='E1' else {0} if v in ('E0','E2') else {0,1}

def main():
    inputs={k:fetch(k) for k in SOURCES}
    lookup=defaultdict(list);label_values=Counter()
    for r in csv.DictReader(StringIO(inputs['labels'].decode('utf-8-sig')),delimiter='\t'):
        if not r['Task ID'].strip() or not r['O*NET-SOC Code'].strip():continue
        h,g=r['human_exposure_agg'],r['gpt4_exposure'];label_values.update([('H',h),('G',g)])
        lookup[key(r['O*NET-SOC Code'],r['Task ID'])].append((norm(r['Task']),h,g))
    book=openpyxl.load_workbook(BytesIO(inputs['times']),read_only=True,data_only=True);sheet=book.active
    it=sheet.values;columns=next(it);days=next(n for n in columns if str(n).startswith('Time spent per day'))
    groups=defaultdict(list);seen=set();status=Counter();counts=Counter()
    for line in it:
        r=dict(zip(columns,line))
        if not r.get('Occupation ID'):continue
        k=key(r['Occupation ID'],r['Task ID']);need(k not in seen,'duplicate time key '+str(k));seen.add(k)
        v=Q(str(r[days]));need(v>=0,'negative weight')
        matches=lookup.get(k,[]);matched=[(h,g) for t,h,g in matches if t==norm(r['Task Name'])]
        reason='matched' if matched else 'text differs' if matches else 'missing key'
        if matched:
            diffs={x-y for h,g in matched for x in labels(h) for y in labels(g)}
            if len(set(matched))>1:reason='conflicting label rows'
            elif len(diffs)>1:reason='partial labels'
        else:diffs={-1,0,1}
        groups[k[0]].append((v,min(diffs),max(diffs),reason));status[reason]+=1
    out={};examples={}
    for code,rows in groups.items():
        total=sum(t for t,*_ in rows);n=len(rows);need(total>0,'zero time total')
        lo=hi=Q(0);unresolved=0
        for t,a,b,reason in rows:
            coef=t/total-Q(1,n);lo+=min(coef*a,coef*b);hi+=max(coef*a,coef*b)
            unresolved+=(a!=b)
        # Order of magnitude around zero is exposed by a separate robust threshold.
        cls='positive' if lo>0 else 'negative' if hi<0 else 'zero' if lo==hi==0 else 'unresolved'
        counts[cls]+=1
        out[code]=dict(n=n,unresolved=unresolved,time_total=str(total),lo=str(lo),hi=str(hi),sign=cls)
    print(json.dumps(dict(input_sha256={k:hashlib.sha256(v).hexdigest() for k,v in inputs.items()},task_rows=len(seen),
          source_labels={f'{k[0]}:{k[1]}':n for k,n in label_values.items()},match_status=status,
          occupations=len(out),signs=counts,positive_one_point=sum(Q(v['lo'])>=Q(1,100) for v in out.values()),negative_one_point=sum(Q(v['hi'])<=-Q(1,100) for v in out.values()),details=out),indent=2))
if __name__=='__main__':main()