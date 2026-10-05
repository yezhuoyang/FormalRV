L=r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\final3\CainXu2026\CainXu2026.sysprog'
with open(L,encoding='utf-8') as f, open('attribution_headers.txt','w',encoding='utf-8') as g:
    for line in f:
        if line.startswith('gadget ') or line.startswith('table ') or line.startswith('params') or line.startswith('program['):
            g.write(line)
