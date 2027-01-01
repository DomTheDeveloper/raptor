'use strict';

// Allocate a fixed local in an earlier local's storage after the latter's
// last possible use. Each loop or branch occupies one top-level position,
// including the condition and every iteration. No intra-loop reuse.
function plan(fn, body, cell, saved) {
  const reuse = new Map();
  if (fn.deep || fn.service || fn.gives || fn.resources?.groups ||
      saved.hand || saved.views.size) return reuse;

  const roots = new Map(), banned = new Set(fn.params.map(p => p.name));
  for (const [i,s] of body.entries()) {
    if (s.k !== 'array' || s.rc || s.object || s.grid || s.grows || s.view ||
        !Number.isSafeInteger(s.exact) || s.exact <= 0 ||
        s.type !== 'int[' + s.exact + ']') continue;
    if (roots.has(s.name)) banned.add(s.name);
    roots.set(s.name, {s, first:i, last:i, type:cell(s).type});
  }
  // Bound the cost of the best-fit scan in large generated functions.
  if (roots.size < 2 || roots.size > 256) return reuse;

  for (const [i,stmt] of body.entries()) {
    const seen = new WeakSet();
    function walk(x) {
      if (!x || typeof x !== 'object' || seen.has(x)) return;
      seen.add(x);
      if (Array.isArray(x)) { x.forEach(walk); return; }
      const root = roots.get(x.name);
      if (root) {
        root.last = i;
        // Reads and stores cannot escape. Reject all whole-value uses
        // (including helper calls), rebinding, shadowing and RC transfers.
        if (i < root.first || (x !== root.s && x.k !== 'index' && x.k !== 'put'))
          banned.add(x.name);
      }
      const source = roots.get(x.from);
      if (source) {
        source.last = i;
        if (i < source.first || x.k !== 'for') banned.add(x.from);
      }
      if (Array.isArray(x.names)) for (const n of x.names) banned.add(n);
      if (x.view?.from) banned.add(x.view.from);
      if (Array.isArray(x.release)) for (const n of x.release) banned.add(n);
      for (const v of Object.values(x)) walk(v);
    }
    walk(stmt);
  }

  const slots = [];
  for (const {s, first, last, type} of roots.values()) {
    if (banned.has(s.name)) continue;
    let best;
    for (const slot of slots) {
      if (slot.last < first && slot.type === type && slot.capacity >= s.exact &&
          (!best || slot.capacity < best.capacity)) best = slot;
    }
    if (best) {
      reuse.set(s, best.owner);
      best.last = last;
    } else slots.push({owner:s.name, capacity:s.exact, last, type});
  }
  return reuse;
}
module.exports = {plan};
