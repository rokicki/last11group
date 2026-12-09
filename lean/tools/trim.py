# Keep only the lines the goal line depends on, and renumber.
#   pypy3 trim.py in.txt goal_line out.txt
import sys
lines = open(sys.argv[1]).read().split('\n')
if lines[-1] == '': lines.pop()
goal = int(sys.argv[2])
need = bytearray(len(lines) + 1); need[goal] = 1
for n in range(goal, 0, -1):
    f = lines[n - 1].split()
    if len(f) == 1: need[n] = 1          # keep the given relators
    elif need[n]: need[abs(int(f[1]))] = 1; need[abs(int(f[2]))] = 1
new = [0] * (len(lines) + 1); k = 0
out = open(sys.argv[3], 'w')
for n in range(1, goal + 1):
    if not need[n]: continue
    k += 1; new[n] = k
    f = lines[n - 1].split()
    if len(f) == 1: out.write(f[0] + '\n'); continue
    i, j = int(f[1]), int(f[2])
    out.write('%s %d %d %s\n' % (f[0], new[i] if i > 0 else -new[-i], new[j] if j > 0 else -new[-j], f[3]))
print('kept', k, 'of', len(lines))
