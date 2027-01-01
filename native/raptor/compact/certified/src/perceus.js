'use strict';
// Lower checked whole-array copies to explicit ownership operations. The input
// remains the reference program for proofs, instrumentation and differential tests.
function copySource(dst, loop) {
  if (!dst.blank || dst.e?.k !== 'num' || dst.e.v !== 0n ||
      loop?.k !== 'for' || loop.line !== dst.line || loop.from ||
      loop.start !== 0n || loop.count !== dst.exact || loop.body.length !== 1) return;
  const p = loop.body[0], isIndex = x => x?.k === 'name' && x.name === loop.name;
  if (p.k === 'put' && p.name === dst.name && isIndex(p.index) &&
      p.e.k === 'index' && isIndex(p.e.index) && !p.e.top && !p.at?.top &&
      !p.fit && !p.e.check && !p.at?.check) return p.e.name;
}

// List storage and logical length are distinct. Fuse only a full-prefix
// initialization loop. Its scalar length assignment survives the fusion.
function listSource(body, i, arrays) {
  const dst = body[i], init = body[i+1], loop = body[i+2], length = body[i+3];
  const view = dst.view, src = arrays.get(view?.from);
  const num = (x,n) => x?.k === 'num' && x.v === n;
  const name = (x,n) => x?.k === 'name' && x.name === n;
  if (!dst.blank || !dst.grows || !src || src.exact > dst.exact ||
      !num(view.lo,0n) || !num(dst.e,0n) || init?.k !== 'var' || !init.counts ||
      !init.name.startsWith('$at') || !num(init.e,0n) || loop?.k !== 'while' ||
      loop.view?.from !== src.name || loop.body.length !== 2 ||
      length?.k !== 'var' || length.name !== '$len_'+dst.name ||
      ![init,loop,length].every(s=>s.line===dst.line)) return;
  const full = x => src.grows ? name(x,'$len_'+src.name) :
    x?.k === 'call' && x.name === 'len' && x.args.length === 1 && name(x.args[0],src.name);
  const at = x => name(x,init.name);
  const [put,step] = loop.body;
  if (full(view.stop) && full(length.e) && loop.e.k === 'binary' &&
      loop.e.op === '<' && at(loop.e.a) && full(loop.e.b) &&
      put.k === 'put' && put.name === dst.name && at(put.index) &&
      !put.fit && !put.at?.check && !put.at?.top &&
      put.e.k === 'index' && put.e.name === src.name && at(put.e.index) &&
      !put.e.check && !put.e.top && step.k === 'set' && step.name === init.name &&
      step.e.k === 'binary' && step.e.op === '+' && at(step.e.a) && num(step.e.b,1n))
    return src.name;
}

function lower(fn, minLength = 1) {
  const body = fn.body;
  if (fn.deep || fn.resources?.groups || fn.gives ||
      !body.some(s => s.k === 'array' && s.blank && (s.grows || s.object || s.exact >= minLength))) return body;

  // Keep the original representation if another pass may retain a view,
  // or an array can be passed by reference. Only local roots can move.
  const arrays = new Map(), banned = new Set(fn.params.map(p => p.name));
  for (const s of body) {
    if (s.k === 'array' && (s.grows || s.object || s.exact >= minLength) && !s.cells && !s.grid &&
        (!s.grows || !fn.service) && s.type === 'int[' + s.exact + ']') arrays.set(s.name, s);
  }
  const listCopies = new Map(), allowedViews = new Set();
  for (let i=0; i<body.length; ++i) {
    const s = body[i];
    if (s.view && arrays.get(s.name) === s) {
      const from = listSource(body, i, arrays);
      if (from) {
        listCopies.set(s,from);
        allowedViews.add(s);
        allowedViews.add(body[i+2]);
      }
    }
  }
  const uses = new WeakMap();
  let incompatible = false;
  function scan(s) {
    const names = new Set(), seen = new WeakSet();
    function walk(x) {
      if (!x || typeof x !== 'object' || seen.has(x)) return;
      seen.add(x);
      if (Array.isArray(x)) { x.forEach(walk); return; }
      if ((x.view && !allowedViews.has(x)) || x.hands || x.parallel) incompatible = true;
      if (x.k === 'call' && x.name === 'len' && x.args.length === 1 &&
          x.args[0].k === 'name' && arrays.has(x.args[0].name) && !arrays.get(x.args[0].name).grows) {
        names.add(x.args[0].name);
        return;
      }
      if (arrays.has(x.name)) {
        names.add(x.name);
        // Reject whole-value uses and shadowing. The canonical copy reads
        // individual elements. It never takes a raw pointer to the owner.
        if (!(x.k === 'index' || x.k === 'put' || x === arrays.get(x.name))) banned.add(x.name);
      }
      if (arrays.has(x.from)) names.add(x.from);
      if (Array.isArray(x.names)) for (const n of x.names) if (arrays.has(n)) banned.add(n);
      for (const v of Object.values(x)) if (v && typeof v === 'object') walk(v);
    }
    walk(s);
    uses.set(s, names);
    return names;
  }
  body.forEach(scan);
  if (incompatible) return body;
  const copies = new Map(), owners = new Set(), ready = new Set();
  for (let i = 0; i < body.length; ++i) {
    const s = body[i];
    if (arrays.get(s.name) !== s || banned.has(s.name)) continue;
    const from = s.grows ? listCopies.get(s) : copySource(s, body[i+1]);
    if (ready.has(from) && (s.grows || (!arrays.get(from).grows && arrays.get(from).exact === s.exact))) {
      copies.set(s, from);
      owners.add(from);
      owners.add(s.name);
    }
    ready.add(s.name);
  }
  if (!copies.size) return body;
  // A remaining raw view could outlive a moved owner in the word emitter.
  for (const s of listCopies.keys()) if (!copies.has(s)) return body;

  // Collapse the pair only after checking the complete loop. The source
  // is now used by the binding itself, and the old loop has disappeared.
  const compact = [];
  for (let i = 0; i < body.length; ++i) {
    const s = body[i];
    if (copies.has(s)) {
      const from = copies.get(s);
      const bind = {k:'rcDup', name:s.name, from, line:s.line, room:s.grows && s.exact};
      uses.set(bind, new Set([s.name, from]));
      compact.push(bind);
      i += s.grows ? 2 : 1;
    } else if (owners.has(s.name) && s.k === 'array') {
      const root = {...s, rc:true};
      uses.set(root, uses.get(s));
      compact.push(root);
    } else compact.push(s);
  }

  // Release after the last use. A conditional can end ownership separately
  // in each arm. Loops retain all live-in owners across their back edges.
  function finish(stmts, live) {
    const last = new Map(), after = new Map(), out = [];
    for (const s of stmts) for (const n of uses.get(s) || scan(s))
      if (live.has(n)) last.set(n, s);
    const drop = (name, line) => ({k:'rcDrop', name, line});
    for (const n of live) {
      const s = last.get(n);
      if (!s) out.push(drop(n, stmts[0]?.line || fn.line));
      else {
        if (!after.has(s)) after.set(s, new Set());
        after.get(s).add(n);
      }
    }
    for (const s of stmts) {
      const end = after.get(s);
      if (!end || s.k === 'return') { out.push(s); continue; }
      if (s.k === 'if') {
        out.push({...s, yes:finish(s.yes, end), no:finish(s.no, end)});
        continue;
      }
      // Read the value and index into scalars first. If a source alias
      // dies here, releasing it before the write can make the target unique.
      if (s.k === 'put') {
        const release = [...end].filter(n => n !== s.name);
        if (release.length) {
          out.push({...s, release});
          if (end.has(s.name)) out.push(drop(s.name, s.line));
          continue;
        }
      }
      if (s.k === 'rcDup' && end.delete(s.from)) out.push({...s, k:'rcMove'});
      else out.push(s);
      for (const n of end) out.push(drop(n, s.line));
    }
    return out;
  }
  return finish(compact, owners);
}

// Both C++ paths use RAII for exits (including retries and exceptions).
// Keep the owner name, never a cached data pointer, across a detachment.
function emitOp(s, env, fresh, line) {
  if (s.k === 'rcDrop') { line(env.get(s.name).owner + '.reset();'); return true; }
  if (s.k !== 'rcMove' && s.k !== 'rcDup') return false;
  const src = env.get(s.from), owner = fresh();
  const rhs = s.k === 'rcMove' ? 'std::move(' + src.owner + ')' : src.owner;
  line('auto ' + owner + ' = ' + rhs + ';');
  const target = {...src, owner, id:'(*' + owner + ')', room:s.room};
  if (s.room && src.size) target.size = {id:String(s.room), lo:BigInt(s.room), hi:BigInt(s.room)};
  env.set(s.name, target);
  return true;
}
function writable(s, env, line) {
  if (s.release) for (const n of s.release) line(env.get(n).owner + '.reset();');
  const a = env.get(s.name);
  if (a.owner) line('if (' + a.owner + '.use_count() != 1) ' + a.owner +
    ' = std::make_shared<' + a.storage + '>(' + a.id + ');');
}

module.exports = {lower, emitOp, writable};
