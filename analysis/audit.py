"""Check the inspection log against every theorem in the release file."""
from pathlib import Path
import re
import sys

module = sys.argv[2] if len(sys.argv) > 2 else 'Saddle'
if module not in ('Saddle', 'Projection', 'Operators', 'LogProduct'):
    raise SystemExit('Expected Saddle, Projection, Operators or LogProduct')
source = Path(module + '.lean').read_text()
log = Path(sys.argv[1]).read_text()
if any(x in log for x in ('sorryAx', 'warning:', 'error:', 'failed')):
    raise SystemExit("Compiler diagnostic or unsupported dependency")
if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|partial)\b', source):
    raise SystemExit("Unexpected source construct")
names = []
stack = []
sections = []
for line in source.splitlines():
    if line.startswith('namespace '):
        stack.append(line.split()[1])
    if line.startswith('section '):
        sections.append(line.split()[1])
    if line.startswith('end '):
        target = line.split()[1]
        if sections and sections[-1] == target:
            sections.pop()
        elif not stack or stack.pop() != target:
            raise SystemExit("Unexpected namespace")
    match = re.match(r"^(?:private )?theorem ([\w.']+)", line)
    if match:
        names.append('.'.join(stack+[match[1]]))
inspections = re.findall(r'^#print axioms (\S+)', source, re.M)
if stack or sections or inspections != names or not names or len(set(names)) != len(names):
    raise SystemExit("Incomplete or duplicate inspections")
reports = re.findall(
    r"^'(?:_private\.(?:Saddle|Projection|Operators|LogProduct)\.\d+\.)?((?:QuadraticIntegral|UnitRuns)\.[^\n ]+)' "
    r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", log, re.M)
if sorted(n for n,_ in reports) != sorted(names):
    raise SystemExit("Axiom reports do not match the source")
for name, deps in reports:
    if deps and not set(deps.split(', ')) <= {'propext','Quot.sound','Classical.choice'}:
        raise SystemExit(f"Unexpected axioms for {name}: {deps}")
print(f"Verified all {len(reports)} axiom reports.")
