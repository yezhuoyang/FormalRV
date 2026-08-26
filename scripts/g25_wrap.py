import re, sys

SCR = r"C:/Users/yezhu/AppData/Local/Temp/claude/c--Users-yezhu-Documents-FormalRV/448b6f16-d487-4408-bbe2-3725f53b97f9/scratchpad"

def wrap(s, indent, width=98):
    toks = s.split(" ")
    lines = []
    cur = " " * indent
    for t in toks:
        if cur.strip() == "":
            cur = cur + t
        elif len(cur) + 1 + len(t) <= width:
            cur = cur + " " + t
        else:
            lines.append(cur)
            cur = " " * (indent + 2) + t
    if cur.strip():
        lines.append(cur)
    return "\n".join(lines)

def main():
    src = sys.argv[1]
    indent = int(sys.argv[2])
    s = open(src, encoding="utf-8").read()
    print(wrap(s, indent))

main()
