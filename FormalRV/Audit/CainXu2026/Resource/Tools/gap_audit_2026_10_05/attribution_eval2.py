exec(open('attribution_eval.py',encoding='utf-8').read().split('d=8.64e13')[0])
d=8.64e13
for n_,l in body('program'):
    m=re.search(r'call (cosetPrepFromZero|cxIQFT)\((.*)\)\s*$', l)
    if m:
        g=m.group(1); e=call_env(g, m.group(2), env0)
        print(f'== {g} line {n_}: {span(g,e)/1e9:,.1f} s', {k:v for k,v in e.items() if not k.startswith('rv_') and v<10**7})
        for v,t in terms(g,e,12): print(f'   {v/1e9:16,.1f} s  {100*v/span(g,e):6.2f}%  {t[:200]}')
        if g=='cosetPrepFromZero':
            n1,e1=find_call('cosetPrepFromZero','mulFromLowConst',e)
            n2,e2=find_call('mulFromLowConst','mulAccConst',e1)
            print('   mulAccConst', {k:v for k,v in e2.items() if not k.startswith('rv_') and v<10**7})
            for v,t in terms('mulAccConst',e2,12): print(f'      {v/1e9:16,.1f} s  {t[:200]}')
