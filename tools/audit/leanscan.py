#!/usr/bin/env python3
"""Shared helpers: read Lean sources as text, strip comments and string literals,
compute the import closure of a module.  Nothing is executed or imported from the repo."""
import os, re, sys

def strip_lean(src):
    """Return src with comments removed and string literals emptied; newlines are kept,
    so line numbers are unchanged."""
    out = []
    i, n = 0, len(src)
    depth = 0
    while i < n:
        c = src[i]
        if depth > 0:
            if src.startswith('/-', i):
                depth += 1; i += 2
            elif src.startswith('-/', i):
                depth -= 1; i += 2
            else:
                out.append('\n' if c == '\n' else ' '); i += 1
            continue
        if src.startswith('/-', i):
            depth = 1; i += 2; continue
        if src.startswith('--', i):
            j = src.find('\n', i)
            if j < 0: j = n
            i = j; continue
        if c == '"':
            j = i + 1
            while j < n:
                if src[j] == '\\': j += 2; continue
                if src[j] == '"': break
                j += 1
            lit = src[i + 1:j]
            out.append('"' + '\n' * lit.count('\n') + '"')
            i = j + 1; continue
        out.append(c); i += 1
    return ''.join(out)

def modules(repo, lib='NahmDR'):
    """module name -> path, for the library folder and its root file."""
    mods = {}
    root = os.path.join(repo, lib + '.lean')
    if os.path.exists(root):
        mods[lib] = root
    d = os.path.join(repo, lib)
    for f in sorted(os.listdir(d)):
        if f.endswith('.lean'):
            mods[lib + '.' + f[:-5]] = os.path.join(d, f)
    return mods

IMPORT = re.compile(r'^\s*(?:public\s+|private\s+)?import\s+([A-Za-z0-9_.]+)', re.M)

def imports_of(path):
    with open(path, encoding='utf-8') as fh:
        txt = strip_lean(fh.read())
    return IMPORT.findall(txt)

def closure(repo, start, lib='NahmDR'):
    mods = modules(repo, lib)
    seen, stack = set(), [start]
    while stack:
        m = stack.pop()
        if m in seen or m not in mods:
            continue
        seen.add(m)
        for k in imports_of(mods[m]):
            if k in mods and k not in seen:
                stack.append(k)
    return seen
