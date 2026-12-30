#!/usr/bin/env python3
"""Generate the paper and Lean indexes; verify local links and module reachability.

Usage: python3 tools/catalog.py [--write]     (Python 3.11+, standard library)
The first line of a paper's README supplies a stable number and a subject.
The first links supply the entry point and any independent finite checks.
"""
import argparse
from collections import defaultdict
from pathlib import Path
import re
import tomllib
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
FORMAL, PAPERS = ROOT/'formal', ROOT/'papers'
TOPICS = {
    'analysis': 'Analysis and inequalities',
    'additive': 'Additive combinatorics and number theory',
    'algebra': 'Algebra, tensors and finite fields',
    'geometry': 'Geometry and fractals',
    'probability': 'Probability and dynamics',
    'combinatorics': 'Combinatorics and discrete geometry',
    'complexity': 'Algorithms and complexity',
}
LINK = re.compile(r'\]\(([^)\s]+)\)')
LOCAL = re.compile(r'https://github\.com/AxelHu/math-research/(?:tree|blob)/main/([^}\s)#]+)')
ENTRY = re.compile(r'<!-- (\d+) ([a-z]+) -->\s*# (.+?)\n')
LIB = re.compile(r'\]\(\.\./\.\./formal/(\w+)\.lean\)')
STANDALONE = re.compile(r'\]\(\.\./\.\./(standalone/[\w/-]+\.lean)\)')
SCRIPT = re.compile(r'\]\(\.\./\.\./tools/(check_\w+\.py)\)')


def check(condition, message):
    if not condition:
        raise ValueError(message)


def module(path):
    return '.'.join(path.relative_to(FORMAL).with_suffix('').parts)


def library(mod):
    return mod.split('.')[0]


def proof_dependencies():
    config = tomllib.loads((ROOT/'lakefile.toml').read_text())
    targets = set(config['defaultTargets'])
    libraries = config.get('lean_lib', [])
    names = {lib['name'] for lib in libraries}
    check(len(names) == len(libraries), 'duplicate library name')
    check(targets <= names, 'unknown default target')
    check(ROOT/config.get('srcDir', '.') == FORMAL, 'unexpected source root')
    paths = {module(p): p for p in FORMAL.rglob('*.lean')}

    # Default targets are in bijection with papers built by this Lake project. An imported support
    # library may have several explicitly named roots in a monograph.
    roots = set()
    for lib in libraries:
        name = lib['name']
        folder = (FORMAL/lib.get('srcDir', '.')).resolve()
        entries = lib.get('roots', [name])
        check(folder.is_relative_to(ROOT) and entries, f'{name}: invalid source roots')
        if name in targets:
            check(folder == FORMAL and entries == [name], f'{name}: unexpected paper root')
        for root in entries:
            check(root.isidentifier() and root not in roots, f'{name}: invalid root {root}')
            path = folder/f'{root}.lean'
            check(path.is_file() and path.resolve().is_relative_to(ROOT), f'missing root: {path}')
            check(paths.get(root, path) == path, f'duplicate module: {root}')
            paths[root] = path
            roots.add(root)
    check(roots == {m for m in paths if '.' not in m}, 'entry-point mismatch')

    graph, cross = defaultdict(set), defaultdict(set)
    for mod, path in paths.items():
        for dep in re.findall(r'^\s*(?:public\s+)?import\s+([\w.]+)', path.read_text(), re.M):
            if library(dep) not in roots:
                continue
            check(dep in paths, f'{mod}: no source for {dep}')
            graph[mod].add(dep)
            if library(mod) in targets and library(dep) != library(mod):
                cross[library(mod)].add(library(dep))
    # A support root must itself be reached by a paper.
    pending = set(targets)
    done = set()
    while pending:
        mod = pending.pop()
        if mod not in done:
            done.add(mod)
            pending.update(graph[mod])
    check(done == set(paths), f'not imported: {sorted(set(paths)-done)}')
    return targets, paths, cross


def standalone_project(entry):
    for parent in (ROOT/entry).parents:
        if parent == ROOT/'standalone':
            break
        if (parent/'lean-toolchain').is_file():
            return parent
    raise ValueError(f'{entry}: no project toolchain')


def paper_proof(folder, info):
    bundled = LIB.search(info)
    separate = STANDALONE.search(info)
    manuscript = '<!-- proof: manuscript -->' in info
    check(sum(map(bool, (bundled, separate, manuscript))) == 1,
          f'{folder}: specify one proof format')
    if manuscript:
        examples = re.search(r'\[Examples\]\(([\w/-]+\.py)\)', info)
        check(examples and (folder/examples[1]).is_file(), f'{folder}: missing examples')
        return 'papers/' + folder.name + '/' + examples[1]
    if bundled:
        return bundled[1]
    entry = Path(separate[1])
    project = standalone_project(entry)
    dependency = re.search(r'\[Lean dependencies\]\(\.\./\.\./(standalone/[\w/-]+)\)', info)
    owner = ROOT/dependency[1] if dependency else project
    files = (ROOT/entry, project/'lean-toolchain', project/'README.md',
             owner/'lean-toolchain', owner/'lakefile.toml', owner/'lake-manifest.json',
             owner/'README.md')
    for path in files:
        check(path.is_file(), f'{folder}: missing {path}')
    if dependency:
        check((project/'check.sh').is_file(), f'{folder}: missing extension check')
        check((owner/'lean-toolchain').read_text().strip() ==
              (project/'lean-toolchain').read_text().strip(), f'{folder}: toolchain mismatch')
    return entry.as_posix()


def catalog():
    rows, scripts = {}, set()
    for folder in sorted(p for p in PAPERS.iterdir() if p.is_dir() and not p.name.startswith('.')):
        info = (folder/'README.md').read_text()
        check(ENTRY.match(info), f'{folder}: missing paper number or subject')
        num, topic, title = ENTRY.match(info).groups()
        check('## Verification' in info, f'{folder}: missing verification scope')
        num = int(num)
        check(num >= 129 and num not in rows and topic in TOPICS, f'{folder}: invalid number or topic')
        lib = paper_proof(folder, info)
        for ext in ('pdf', 'tex'):
            check((folder/f'paper.{ext}').is_file(), f'{folder}: missing {ext}')
        files = SCRIPT.findall(info)
        scripts.update(files)
        rows[num] = (topic, folder.name, title, lib, files)
    check(scripts == {p.name for p in (ROOT/'tools').glob('check_*.py')},
          'unlisted or missing finite-check script')
    return dict(sorted(rows.items()))


def paper_index(rows):
    page = ['# Papers', '', '[Home](../README.md) · [Lean proof map](../formal/README.md) · '
            '[Reproduction](../tools/README.md)', '',
            'Select a title for the result and its formal scope. Numbers are stable '
            'identifiers, not a reading order. All manuscripts are preprints.', '']
    page += ['[Earlier catalogue](https://github.com/AxelHu/entropy-and-tensors/tree/main/papers)', '']
    for key, topic in TOPICS.items():
        if not any(row[0] == key for row in rows.values()):
            continue
        page += [f'## {topic}', '', '| No. | Paper and verification notes | Files |',
                 '| ---: | --- | --- |']
        for n, (tag, folder, title, lib, _) in rows.items():
            if key == tag:
                if lib.startswith('papers/'):
                    proof = f'[Examples]({lib.removeprefix("papers/")})'
                else:
                    entry = lib if lib.startswith('standalone/') else f'formal/{lib}.lean'
                    proof = f'[Lean](../{entry})'
                page.append(f'| {n:02} | [{title}]({folder}/) | [PDF]({folder}/paper.pdf) · '
                            f'[TeX]({folder}/paper.tex) · {proof} |')
        page.append('')
    return '\n'.join(page)


def lean_index(rows, paths, cross):
    page = ['# Formal proofs', '', '[Home](../README.md) · [Papers](../papers/README.md) · '
            '[Reproduction](../tools/README.md)', '',
            '[Earlier libraries](https://github.com/AxelHu/entropy-and-tensors/tree/main/formal) retain their original names. Each entry file imports a directory with the same stem. '
            'The last two columns distinguish direct Lean library imports from companion papers '
            'linked in the TeX. A citation need not be a formal dependency, and some mathematical '
            'dependencies have no import.', '',
            'For the exact boundary between machine proofs, manuscript arguments and examples, '
            'follow a paper number.', '',
            '| No. | Entry point | Source | Imports | Cites |', '| ---: | --- | --- | --- | --- |']
    papers = {r[1]: i for i, r in rows.items()}

    def dependency_link(dep):
        path = paths[dep]
        dest = path.name if path.parent == FORMAL else '../'+path.relative_to(ROOT).as_posix()
        return f'[{dep}]({dest})'

    for n, (_, folder, _, lib, _) in rows.items():
        if lib.startswith('papers/'):
            continue
        if lib.startswith('standalone/'):
            project = standalone_project(lib).relative_to(ROOT)
            page.append(f'| [{n:02}](../papers/{folder}/) | [{Path(lib).stem}](../{lib}) | '
                        f'[Separate project](../{project}/) | See project | — |')
            continue
        deps = ', '.join(map(dependency_link, sorted(cross[lib]))) or '—'
        size = sum(library(m) == lib for m in paths)
        source_cell = f'[{size-1} modules]({lib}/)' if size > 1 else f'[single file]({lib}.lean)'
        cited = {ref.split('/')[1] for ref in LOCAL.findall((PAPERS/folder/'paper.tex').read_text())
                 if ref.startswith('papers/')}
        refs = ', '.join(f'[{papers[f]:02}](../papers/{f}/)' for f in sorted(cited, key=papers.get)) or '—'
        page.append(f'| [{n:02}](../papers/{folder}/) | [`{lib}`]({lib}.lean) | '
                    f'{source_cell} | {deps} | {refs} |')
    return '\n'.join(page) + '\n'


def validate_links():
    checks = 0
    paths = [ROOT/'README.md', FORMAL/'README.md', ROOT/'tools/README.md',
             *(ROOT/'collections').rglob('*.md'), *(ROOT/'standalone').rglob('README.md'),
             *PAPERS.rglob('*.md'), *PAPERS.rglob('paper.tex')]
    for path in paths:
        s = path.read_text()
        refs = [(ROOT, x) for x in LOCAL.findall(s)]
        if path.suffix == '.md':
            refs.extend((path.parent, x) for x in LINK.findall(s)
                        if not x.startswith(('https:', 'http:', 'mailto:', '#')))
        for base, ref in refs:
            target = (base/unquote(ref.split('#')[0])).resolve()
            check(target.is_relative_to(ROOT) and target.exists(), f'broken: {path} -> {ref}')
            if '#' in ref and target.suffix == '.md':
                frag = unquote(ref.split('#', 1)[1])
                titles = re.findall(r'^#+ (.*?)$', target.read_text(), re.M)
                slugs = {re.sub(r'[^a-z0-9 -]', '', t.lower()).replace(' ', '-') for t in titles}
                check(frag in slugs, f'broken anchor: {path} -> {ref}')
            checks += 1
    return checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate both indexes first')
    rows = catalog()
    libs, paths, cross = proof_dependencies()
    bundled = [row[3] for row in rows.values() if not row[3].startswith(('standalone/', 'papers/'))]
    check(len(libs) == len(bundled) and libs == set(bundled),
          'paper/library mismatch')
    write = parser.parse_args().write
    for target, expected in ((PAPERS/'README.md', paper_index(rows)),
                             (FORMAL/'README.md', lean_index(rows, paths, cross))):
        if write:
            target.write_text(expected)
        check(target.read_text() == expected, f'out of date: {target} (use --write)')
    print(f'{len(rows)} papers, {len(paths)} root-project Lean files, {sum(map(len, cross.values()))} '
          f'direct library imports, {validate_links()} local references OK')


if __name__ == '__main__':
    main()
