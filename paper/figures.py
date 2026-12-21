"""Write ring.svg: the ring for n = 6, d = 2 with one independent transversal."""
from math import cos, sin, radians
from pathlib import Path

N, R, S = 6, 120, 360 / 6
INK, JADE, PAPER, RULE, LACQ = '#152B38', '#4d9d98', '#F0F5F5', '#B9CDCC', '#994925'
cx = cy = 170


def at(i, y):
    a = radians(90 - S * i)
    # radial unit (cos a, sin a); tangential (-sin a, cos a); SVG y points down
    x = R * cos(a) - y * sin(a)
    z = R * sin(a) + y * cos(a)
    return cx + x, cy - z


offs = {'a': -27, 'b': -10, 'c': 10, 'e': 27}
out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="340" height="340" viewBox="0 0 340 340">',
       '<rect width="340" height="340" fill="white"/>']
for i in range(N):
    a = 90 - S * i
    x, y = at(i, 0)
    out.append(f'<rect x="{x-11:.1f}" y="{y-38:.1f}" width="22" height="76" rx="7" fill="{PAPER}" '
               f'stroke="{RULE}" transform="rotate({-a:.1f} {x:.1f} {y:.1f})"/>')
for i in range(N):
    j = (i + 1) % N
    for u in 'ab':
        for v in 'ce':
            (x1, y1), (x2, y2) = at(i, offs[u]), at(j, offs[v])
            out.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{JADE}" stroke-width="1.2"/>')
for i in range(N):
    for k, o in offs.items():
        x, y = at(i, o)
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="3.6" fill="{INK}"/>')
    x, y = at(i, offs['a'])
    out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="7" fill="none" stroke="{LACQ}" stroke-width="1.8"/>')
out.append(f'<text x="{cx}" y="{cy-4}" text-anchor="middle" font-family="sans-serif" font-size="14" fill="#4B626B">n = 6, d = 2</text>')
out.append(f'<text x="{cx}" y="{cy+16}" text-anchor="middle" font-family="sans-serif" font-size="14" fill="#4B626B">2dⁿ = 128</text>')
out.append('</svg>')
Path(__file__).with_name('ring.svg').write_text('\n'.join(out) + '\n')
