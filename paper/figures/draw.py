"""Draw a floor word and one admissible delay on the half plateau."""
from pathlib import Path
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch
fig, ax = plt.subplots(figsize=(7.4, 2.05))
ax.set(xlim=(-2.75, 7.45), ylim=(-.58, 1.77))
ax.axis('off')
for y, label, bits in [(1, 'Floor word', '10101010'), (0, 'One delay', '10011010')]:
    ax.text(-.65, y, label, ha='right', fontsize=13, weight='bold', color='#173452', va='center')
    ax.plot(range(8), [y]*8, color='#afbeca', lw=1, zorder=0)
    for t, b in enumerate(bits):
        color = '#b24923' if y == 0 and t in (2, 3) else '#12686a'
        ax.scatter(t, y, s=450, color=color if b=='1' else 'white', edgecolors=color, lw=2)
        ax.text(t, y, b, color='white' if b=='1' else color, fontsize=12, ha='center', va='center')
        if y:
            ax.text(t, 1.58, str(t), color='#364962', ha='center', va='center', fontsize=11)
ax.text(-.65, 1.58, 'Date', ha='right', color='#364962', va='center', fontsize=11)
ax.add_patch(FancyArrowPatch((2, .31), (3, .31), connectionstyle='arc3,rad=-.35',
                              arrowstyle='-|>', color='#b24923', lw=2, mutation_scale=15))
fig.savefig(Path(__file__).with_name('delay.png'), dpi=320, bbox_inches='tight', pad_inches=.025)
