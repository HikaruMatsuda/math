#!/usr/bin/env python3
"""Extract a greedy reproducible witness subset from the raw search logs."""
import ast, glob, json, re
from group_logic import certified
data=[]
for f in sorted(glob.glob("maeda-extended-data/*.log")):
    s=open(f).read()
    k=int(f.split("/")[-1].split(".")[0])
    d=k//12-int(k%12==2)
    entries=[(int(l),ast.literal_eval(ds)) for l,ds in re.findall(r"^(\d+): (\[[0-9, ]+\]);",s,re.M)]
    def score(t): return certified(d,t)
    if not score(entries): continue
    for i in range(len(entries)-1,-1,-1):
        reduced=entries[:i]+entries[i+1:]
        if score(reduced):entries=reduced
    data.append({"weight":k,"dimension":d,"types":entries})
print(json.dumps(data,indent=2))
