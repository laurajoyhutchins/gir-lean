#!/usr/bin/env python3
"""Report the module change cone without building Lean or claiming qualification."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from girtools.project import ROOT, Project
from girtools.graph import topological_order
from girtools.policy import requires_kernel


def impact(graph, changed, broad=False):
    reasons = {}
    for name in topological_order(graph):
        if broad:
            reasons[name] = 'verification context changed'
        elif name in changed:
            reasons[name] = 'source changed'
        else:
            deps = [d for d in graph[name] if d in reasons]
            if deps:
                reasons[name] = 'depends on ' + ', '.join(deps)
    return reasons


def report(base):
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=ROOT)
    if git('status', '--porcelain', '--untracked-files=all'):
        raise ValueError('change impact requires a clean committed checkout')
    p = Project()
    modules = p.qualification_modules()
    graph = p.graph(modules)
    paths = {m.path.relative_to(ROOT).as_posix(): n for n, m in modules.items()}
    head = git('rev-parse', 'HEAD').decode().strip()
    try:
        base = git('rev-parse', '--verify', '--end-of-options', base + '^{commit}').decode().strip()
        delta = [os.fsdecode(x) for x in git('diff', '--no-renames', '--name-only', '-z', base, head, '--').split(b'\0') if x]
        def read(path):
            def at(ref):
                return git('show', ref + ':' + path).decode() if git('ls-tree', '-z', ref, '--', path) else ''
            return at(base), at(head)
        changed = {paths[x] for x in delta if x in paths}
        broad = requires_kernel([x for x in delta if x not in paths], read)
    except (OSError, ValueError, subprocess.CalledProcessError):
        changed, broad = set(), True
    reasons = impact(graph, changed, broad)
    return {'base': base, 'head': head, 'modules': len(graph), 'direct': sorted(changed),
            'affected': reasons, 'unchanged': len(graph)-len(reasons), 'context_changed': broad}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--base', default='HEAD^1')
    ap.add_argument('--summary', action='store_true')
    args = ap.parse_args()
    result = report(args.base)
    print(json.dumps(result, indent=2))
    if args.summary and os.getenv('GITHUB_STEP_SUMMARY'):
        with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a') as out:
            out.write('\n### Module change impact (not qualification evidence)\n\n')
            out.write(f"Direct source changes: {len(result['direct'])}; affected: {len(result['affected'])}/{result['modules']}; unchanged: {result['unchanged']}.\n\n")
            out.write('Existing CI gates remain authoritative.\n')


if __name__ == '__main__':
    main()
