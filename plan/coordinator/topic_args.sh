#!/bin/sh
# topic_args.sh <lang> <topic> [limit] : print build-topic args JSON for the not-yet-built entries
S=$(cd "$(dirname "$0")" && pwd)
cd "$S/../.." && python3 $S/topic_entries.py $1 $2 2>/dev/null | python3 -c "
import json,sys;d=json.load(sys.stdin);d['entries']=[{k:e[k] for k in ('id','title','slug','tier','time')}|{'exists':False} for e in d['entries'] if not e['exists']];d.pop('has_conventions');d['limit']=${3:-8};print(json.dumps(d,separators=(',',':'),ensure_ascii=False))"
