'use strict';
// Unit-cost edit distance on byte strings. Match a checked recurrence, including
// its boundaries, contracts, every write and the returned cell. Unrecognized
// shapes use the ordinary emitter. No identifier spelling or input is fixed.
const skip = Symbol('different recurrence');
function need(ok) { if (!ok) throw skip; }

// Fail closed on new node annotations, in particular arithmetic policies,
// checked stores, transfers of control and input restrictions.
function node(v, kind, fields) {
  need(v && v.k === kind);
  const allowed = fields.split(' ');
  for (const key of Object.keys(v))
    need(key === 'k' || key === 'line' || allowed.includes(key) || v[key] === undefined);
}
function sequence(body, count) { need(Array.isArray(body) && body.length === count); return body; }

function match(e, p) {
  if (typeof p === 'string') {
    node(e, 'name', 'name');
    need(e.name === p);
  } else if (typeof p === 'bigint') {
    node(e, 'num', 'v');
    need(e.v === p);
  } else if (p[0] === 'index') {
    node(e, 'index', 'name index site');
    need(e.name === p[1]);
    match(e.index, p[2]);
  } else if (p[0] === 'len') {
    node(e, 'call', 'name args');
    need(e.name === 'len');
    match(sequence(e.args, 1)[0], p[1]);
  } else {
    node(e, 'binary', 'op a b');
    need(e.op === p[0]);
    if ((e.op === '+' || e.op === '==' || e.op === '!=') && matches(e.b, p[1])) {
      match(e.a, p[2]);
    } else {
      match(e.a, p[1]);
      match(e.b, p[2]);
    }
  }
}
function matches(e, p) {
  try { match(e, p); return true; }
  catch (err) { if (err !== skip) throw err; return false; }
}
function set(s, name, p) {
  node(s, 'set', 'name e');
  need(s.name === name);
  match(s.e, p);
}
function put(s, name, index, value) {
  node(s, 'put', 'name index e at');
  need(s.name === name);
  match(s.index, index);
  match(s.at, ['index', name, index]);
  match(s.e, value);
}
// A minimum of exactly these three expressions, in any order or grouping.
function minimum(e, terms) {
  if (e && e.k === 'call' && e.name === 'min') {
    node(e, 'call', 'name args');
    for (const child of sequence(e.args, 2)) minimum(child, terms);
  } else {
    const j = terms.findIndex(p => matches(e, p));
    need(j >= 0);
    terms.splice(j, 1);
  }
}
function recognize(f) {
  need(f && f.mode === 'finite' && !f.service && !f.resources && !f.maybe &&
       !f.unit && !f.fields && !f.externalIO && !f.deep && !f.num && !f.wraps &&
       !f.nonzero && !f.flow && !f.domain && !f.when && !f.usesFinite &&
       !f.requires.length && !f.assertions.length && !f.handled?.length &&
       !f.demands?.length && !f.failures?.length && !f.hazards?.size &&
       f.type === 'int' && f.declaration === 'int' && !['min','len'].includes(f.name));
  node(f.returns, undefined, 'type declaration');
  need(f.returns.type === 'int' && f.returns.declaration === 'int');

  const names = new Set();
  function bind(s) {
    need(typeof s.name === 'string' && !names.has(s.name));
    names.add(s.name);
    return s.name;
  }
  function local(s, kind, value) {
    node(s, kind, 'name e type declaration inferred counts');
    need(s.type === 'int' && (s.declaration === undefined || s.declaration === 'int'));
    match(s.e, value);
    return bind(s);
  }
  const [rowDecl, initial, init, outer, ret] = sequence(f.body, 5);
  node(outer, 'for', 'name from body');
  const params = sequence(f.params, 2);
  const i = params.findIndex(p => p.name === outer.from);
  need(i >= 0);
  const [a, b] = [params[i], params[1-i]];
  const limits = [a, b].map(p => {
    node(p, undefined, 'name type declaration');
    bind(p);
    const m = /^text\[([1-9][0-9]*)\]$/.exec(p.type);
    need(m && p.type === p.declaration && Number(m[1]) <= 65536);
    return Number(m[1]);
  });
  node(rowDecl, 'array', 'name e declaration exact type');
  const row = bind(rowDecl);
  need(Number.isSafeInteger(rowDecl.exact) && rowDecl.exact > limits[1] &&
       rowDecl.declaration === 'int[=' + rowDecl.exact + ']' && rowDecl.type === 'int[' + rowDecl.exact + ']');
  match(rowDecl.e, 0n);

  const plus = (x, y = 1n) => ['+',x,y], at = j => ['index',row,j];
  const len = ['len',b.name];
  function loop(start, s, count) {
    const j = local(start, 'var', 0n);
    node(s, 'while', 'counter e body');
    match(s.e, ['<',j,len]);
    const body = sequence(s.body, count);
    set(body[count - 1], j, plus(j));
    return j;
  }
  const first = loop(initial, init, 2);
  put(init.body[0], row, plus(first), plus(first));
  const x = bind(outer);
  const [d, advance, l, innerStart, inner] = sequence(outer.body, 5);
  const diagonal = local(d, 'var', at(0n));
  put(advance, row, 0n, plus(at(0n)));
  const left = local(l, 'var', at(0n));
  const j = loop(innerStart, inner, 9);
  const [element, up, temp, test, diff, next, write, save] = inner.body;
  const y = local(element, 'let', ['index',b.name,j]);
  const above = local(up, 'let', at(plus(j)));
  const cond = local(temp, 'var', 0n);
  node(test, 'if', 'e yes no');
  const eq = matches(test.e, ['==',x,y]);
  if (!eq) match(test.e, ['!=',x,y]);
  set(sequence(test.yes, 1)[0], cond, eq ? 0n : 1n);
  set(sequence(test.no, 1)[0], cond, eq ? 1n : 0n);
  const change = local(diff, 'let', cond);
  node(next, 'set', 'name e');
  need(next.name === left);
  const terms = [plus(left), plus(above), plus(diagonal, change)];
  minimum(next.e, terms);
  need(!terms.length);
  put(write, row, plus(j), left);
  set(save, diagonal, above);
  node(ret, 'return', 'e');
  match(ret.e, at(len));
  return {argA:i+1, argB:2-i, limits};
}

// Myers' bit-vector update, strip-mined by the pattern. For block [j,j+w),
// boundary[i] begins as D(i+1,j)-D(i,j) and leaves as the same difference
// at j+w. Each is in {-1,0,1} by the unit-cost recurrence. At j=0 all
// differences are +1. The two masks vp,vn encode +1,-1 differences along
// the pattern within a row. D(0,j)=j initializes vp to all ones. The input
// difference -1 seeds the low bit of the diagonal match carry. Extract the
// real last bit (including a partial block) before injecting the input
// difference into the shifted masks. Summing the last boundary telescopes
// from D(0,m)=m to D(n,m). All shift counts are 0..63 and unsigned carries
// above the block are discarded. D(i,j) <= max(i,j), so scores fit int64_t.
function kernel(cap) {
  return `
static uint64_t row_distance(const uint8_t *a, size_t n, const uint8_t *b, size_t m) {
    if (!m) return n;
    if (!n) return m;
    int8_t boundary[${cap}];
    uint64_t masks[256];
    for (size_t start = 0; start < m; start += 64) {
        const size_t width = m - start < 64 ? m - start : 64;
        // Volatile stores keep this freestanding even without a memset symbol.
        for (unsigned c = 0; c < 256; ++c) static_cast<volatile uint64_t *>(masks)[c] = 0;
        for (size_t k = 0; k < width; ++k) masks[b[start + k]] |= uint64_t(1) << k;
        uint64_t vp = ~uint64_t(0), vn = 0;
        for (size_t i = 0; i < n; ++i) {
            const int in = start ? boundary[i] : 1;
            const uint64_t eq = masks[a[i]];
            const uint64_t xv = eq | vn;
            const uint64_t seeded = eq | uint64_t(in < 0);
            const uint64_t xh = ((((seeded & vp) + vp) ^ vp) | seeded);
            uint64_t ph = vn | ~(xh | vp), mh = vp & xh;
            boundary[i] = int((ph >> (width - 1)) & 1) - int((mh >> (width - 1)) & 1);
            ph = (ph << 1) | uint64_t(in > 0);
            mh = (mh << 1) | uint64_t(in < 0);
            vp = mh | ~(xv | ph);
            vn = ph & xv;
        }
    }
    int64_t result = int64_t(m);
    for (size_t i = 0; i < n; ++i) result += boundary[i];
    return uint64_t(result);
}
`;
}

module.exports = function rowDP(functions, direct) {
  if (functions.length !== 1) return null;
  try {
    const {argA,argB,limits} = recognize(functions[0]);
    return direct(kernel(limits[0]), 3, `
    const size_t n = byte_length(argv[${argA}]), m = byte_length(argv[${argB}]);
    if (n > ${limits[0]} || m > ${limits[1]}) return error("CapacityError");
    return decimal_line(row_distance(reinterpret_cast<const uint8_t*>(argv[${argA}]), n,
                                    reinterpret_cast<const uint8_t*>(argv[${argB}]), m), false);`);
  } catch (err) {
    if (err !== skip) throw err;
    return null;
  }
};
