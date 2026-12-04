import json, sys
J = sys.argv[1]
for l in open(J):
    d = json.loads(l)
    if d.get('type') != 'result': continue
    v = d.get('result') or {}
    if not isinstance(v, dict): continue
    i = v.get('id', '?')
    for s in v.get('spec_change_requests', []) or []: print('SPEC', i, '::', s[:500])
    for q in v.get('quality', []) or []: print('QUAL', i, '::', q[:500])
    for m in v.get('mechanical', []) or []:
        if any(k in m for k in ('SYLLABUS', 'ANNOTATION_EFFECTS', 'outside')): print('OUT', i, '::', m[:300])
