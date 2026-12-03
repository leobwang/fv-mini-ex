#!/usr/bin/env python3
"""Renumber or move Lean problem folders: a wrapper for `tools/renumber.py lean`.

Usage: tools/lean_renumber.py MAPPING.json [--apply]
See tools/renumber.py for the mapping format and what is rewritten.
"""
import subprocess
import sys
from pathlib import Path

sys.exit(subprocess.call([sys.executable, str(Path(__file__).with_name("renumber.py")), "lean", *sys.argv[1:]]))
