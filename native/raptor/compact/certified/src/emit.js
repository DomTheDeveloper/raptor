'use strict';
const R = require('./engine.js');
const RC = require('./perceus.js');
const specialize = require('./fast.js');
const Leap = require('./leap.js');

// The generic path computes with GMP throughout. A pure scalar kernel can
// return early if every conversion, operation and contract fits exactly.
const runtime = String.raw`// Compile with g++ -std=c++17 program.cpp -pthread -lgmpxx -lgmp
#include <algorithm>
#include <mutex>
#include <gmpxx.h>
#include <cstring>
#include <memory>
#include <climits>
#include <cstdlib>
#include <new>
#include <iostream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

using Z = mpz_class;
using List = std::vector<Z>;
using Text = std::string;
using Tag = std::string_view;

`;
const answers = String.raw`struct Answer {
    Z value;
    Tag error;
    explicit operator bool() const { return error.empty(); }
};
inline Answer good(Z z) { return {std::move(z), {}}; }
inline Answer bad(Tag message) { return {{}, message}; }
`;
const errors = String.raw`inline int report(Tag error) { std::cerr << error << (error.size()>=5 && error.substr(error.size()-5)=="Error" ? "" : "Error") << '\n'; return 1; }

// Finite programs can still ask for more digits than the host can store.
// GMP cannot recover from a failed allocation, so stop with a named error
// instead of its abort(). One request above 1 GiB counts as exhaustion.
constexpr size_t hostLimit = size_t(1) << 30;
[[noreturn]] inline void exhausted() {
    std::cout.flush();
    std::cerr << "HostLimitError\n" << std::flush;
    std::_Exit(1);
}
`;
const allocation = String.raw`inline void *hostAllocate(size_t n) {
    void *p = n <= hostLimit ? std::malloc(n) : nullptr;
    if (!p) exhausted();
    return p;
}
inline void *hostResize(void *old, size_t, size_t n) {
    void *p = n <= hostLimit ? std::realloc(old, n) : nullptr;
    if (!p) exhausted();
    return p;
}
inline void hostFree(void *p, size_t) { std::free(p); }
inline void guardHost() {
    mp_set_memory_functions(hostAllocate, hostResize, hostFree);
    std::set_new_handler(exhausted);
}

`;
const input = String.raw`inline Answer decimal(Tag s) {
    if (!s.empty() && s.front() == '+') {
        s.remove_prefix(1);
        if (!s.empty() && s.front() == '-') return bad("NumberFormat");
    }
    const size_t first = !s.empty() && s.front() == '-';
    if (first == s.size() || s.find_first_not_of("0123456789", first) != Tag::npos)
        return bad("NumberFormat");
    Z n;
    if (parseDecimal(n, s)) return bad("NumberFormat");
    return good(std::move(n));
}

// An array on its way into a function: where it starts and how many elements it has.
struct Span {
    Z *from; size_t n;
    Span(const List &a) : from(const_cast<Z *>(a.data())), n(a.size()) {}
    Span(const Span &a, const Z &top) : from(a.from), n(top.get_ui()) {}
    Span(const Span &a) = default;
    Span &operator=(const Span &a) = default;
    size_t size() const { return n; }
    Z &operator[](size_t i) const { return from[i]; }
    Z *begin() const { return from; }
    Z *end() const { return from + n; }
};

inline Tag readList(Tag s, List &a, size_t cap, bool exact) {
    if (s.size() < 2 || s.front() != '[' || s.back() != ']') return "Invalid";
    s = s.substr(1, s.size()-2);
    if (s.empty()) return {};
    for (;;) {
        const size_t comma = s.find(',');
        auto part = s.substr(0, comma);
        while (!part.empty() && part.front() == ' ') part.remove_prefix(1);
        while (!part.empty() && part.back() == ' ') part.remove_suffix(1);
        auto x = decimal(part);
        if (!x) return x.error;
        if (a.size() == cap) return exact ? "Invalid" : "Capacity";
        a.push_back(std::move(x.value));
        if (comma == Tag::npos) return {};
        s.remove_prefix(comma+1);
    }
}

inline Answer divide(const Z &a, const Z &b, bool remainder) {
    if (b == 0) return bad("DivideByZero");
    Z z;
    if (remainder) mpz_tdiv_r(z.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    else mpz_tdiv_q(z.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return good(std::move(z));
}

inline Z item(const Text &s, size_t n) { return static_cast<unsigned char>(s[n]); }
inline const Z &item(const List &a, size_t n) { return a[n]; }
inline const Z &item(const Span &a, size_t n) { return a[n]; }
// Elements whose range was proved are kept in the smallest machine type that holds them.
template<class T> Z item(const std::vector<T> &a, size_t n) {
    if constexpr (std::is_signed_v<T>) return Z(static_cast<long>(a[n]));
    else return Z(static_cast<unsigned long>(a[n]));
}
template<class T> void keep(std::vector<T> &a, size_t n, const Z &x) {
    if constexpr (std::is_signed_v<T>) a[n] = static_cast<T>(x.get_si());
    else a[n] = static_cast<T>(x.get_ui());
}
template<class A> Answer lookup(const A &a, const Z &n) {
    if (n < 0 || n >= a.size()) return bad("OutOfBounds");
    return good(item(a, n.get_ui()));
}
// A list: only the elements below its length exist.
template<class A> Answer lookup(const A &a, const Z &n, const Z &top) {
    if (n >= top) return bad("OutOfBounds");
    return lookup(a, n);
}

inline Z bitCount(Z n, bool sign) {
    if (n < 0) { n = -1 - n; sign = true; }
    if (n == 0) return 1;
    return Z(mpz_sizeinbase(n.get_mpz_t(), 2)) + int(sign);
}
`;

function cliRuntime(compact) {
  if(!compact)return runtime+answers+errors+allocation+
    input.replace('parseDecimal(n, s)','mpz_set_str(n.get_mpz_t(), Text(s).c_str(), 10)');
  const header=require('node:fs').readFileSync(__dirname+'/exact-cli.h','utf8');
  return header+answers+'constexpr size_t hostLimit = size_t(1) << 30;\n'+
    allocation.replace('    std::set_new_handler(exhausted);','')+String.raw`
inline int parseDecimal(Z &n, Tag s) {
    // A list element can be a slice ending just before a comma or ']'.
    char *digits = static_cast<char *>(hostAllocate(s.size()+1));
    std::memcpy(digits, s.data(), s.size());
    digits[s.size()] = 0;
    int failed = mpz_set_str(n.get_mpz_t(), digits, 10);
    hostFree(digits, s.size()+1);
    return failed;
}
`+input.replaceAll('std::vector<','Cells<');
}

/* Arrays as machine words, for the fast path. Each of these says no if an element is not
   in lo..hi, or if the text is anything but a plain list. Then the exact path takes over,
   and it also names what is wrong with the input. */
const arrays = String.raw`
template<class T> bool words(const List &from, std::vector<T> &to, T lo, T hi) {
    to.clear();to.reserve(from.size());
    for (const Z &z : from) {
        if constexpr (std::is_signed_v<T>) { if (!z.fits_slong_p()) return false; const long x = z.get_si(); if (x < long(lo) || x > long(hi)) return false; to.push_back(T(x)); }
        else { if (!z.fits_ulong_p()) return false; const unsigned long x = z.get_ui(); if (x < (unsigned long)(lo) || x > (unsigned long)(hi)) return false; to.push_back(T(x)); }
    }
    return true;
}
template<class T, class U> bool words(const std::vector<U> &from, std::vector<T> &to, U lo, U hi) {
    bool all = true;
    for (const U x : from) all &= x >= lo && x <= hi;
    if (all) to.assign(from.begin(), from.end());
    return all;
}
template<class T> bool readWords(Tag s, std::vector<T> &a, size_t cap, T lo, T hi) {
    if (s.size() < 2 || s.front() != '[' || s.back() != ']') return false;
    const char *at = s.data()+1, *const end = s.data()+s.size()-1;
    if (at == end) return true;
    a.reserve(std::min(cap, s.size()/2));
    for (;;) {
        while (at < end && *at == ' ') ++at;
        const bool minus = at < end && *at == '-';
        if (minus) ++at;
        // Eighteen digits always fit. A longer one goes the slow way, unless it is short of the limit.
        uint64_t n = 0;const char *const first = at;
        for (; at < end && *at >= '0' && *at <= '9'; ++at) {
            const uint64_t digit = uint64_t(*at-'0');
            if (at-first >= 18 && n > (uint64_t(INT64_MAX)-digit)/10) return false;
            n = n*10+digit;
        }
        if (at == first) return false;
        while (at < end && *at == ' ') ++at;
        const int64_t x = minus ? -int64_t(n) : int64_t(n);
        if constexpr (std::is_signed_v<T>) { if (x < int64_t(lo) || x > int64_t(hi)) return false; }
        else if ((minus && n) || n < uint64_t(lo) || n > uint64_t(hi)) return false;
        if (a.size() == cap) return false;
        a.push_back(T(x));
        if (at == end) return true;
        if (*at++ != ',') return false;
    }
}
`;
// A program without a halting proof can be given a step limit. One step is one
// trip of a while loop, or one call of a function to itself.
const limits = String.raw`
constexpr uint64_t stepLimit = INT64_MAX;
inline bool readLimit(Tag s, uint64_t &n) {
    if (s.empty() || s.find_first_not_of("0123456789") != Tag::npos) return false;
    n = 0;
    for (const char c : s) {
        const uint64_t digit = uint64_t(c-'0');
        if (n > (stepLimit-digit)/10) return false;
        n = n*10+digit;
    }
    return true;
}
`;
/* Calls inside an expression use the machine stack. The program runs on a stack of its
   own, of up to a quarter of the free memory. The system adds memory to it page by page,
   as the calls get deeper. So depth is limited by memory, like the size of a number. */
const recursion = String.raw`
#include <cstdio>
#include <pthread.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <unistd.h>
static const char *stackTop = nullptr;
static size_t stackRoom = 0;
// A quarter of the memory that is free now. More could make the system stop the program.
inline size_t memoryRoom() {
    const long pages = sysconf(_SC_PHYS_PAGES), page = sysconf(_SC_PAGESIZE);
    size_t all = pages > 0 && page > 0 ? size_t(pages)*size_t(page) : size_t(1)<<30;
    for (const char *path : {"/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory/memory.limit_in_bytes"})
        if (std::FILE *file = std::fopen(path, "r")) {
            unsigned long long most = 0;
            if (std::fscanf(file, "%llu", &most) == 1 && most > 0 && most < all) all = size_t(most);
            std::fclose(file);
        }
    if (std::FILE *file = std::fopen("/proc/meminfo", "r")) {
        char row[128]; unsigned long long free = 0;
        while (std::fgets(row, sizeof row, file))
            if (std::sscanf(row, "MemAvailable: %llu", &free) == 1 && free > 0) { if (free*1024 < all) all = size_t(free*1024); break; }
        std::fclose(file);
    }
    return all/4;
}
struct Launch { int (*body)(int, char **); int argc; char **argv; int status; };
inline void *launched(void *raw) {
    Launch *job = static_cast<Launch *>(raw);
    stackTop = static_cast<const char *>(__builtin_frame_address(0));
    job->status = job->body(job->argc, job->argv);
    return nullptr;
}
inline int onLargeStack(int (*body)(int, char **), int argc, char **argv) {
    Launch job{body, argc, argv, 1};
    for (size_t size = memoryRoom() & ~size_t(65535); size >= size_t(16)<<20; size = size/2 & ~size_t(65535)) {
        void *base = mmap(nullptr, size, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0);
        if (base == MAP_FAILED) continue;
        pthread_attr_t attr; pthread_t thread;
        bool made = pthread_attr_init(&attr) == 0 && pthread_attr_setstack(&attr, base, size) == 0;
        stackRoom = size-(size_t(4)<<20);
        made = made && pthread_create(&thread, &attr, launched, &job) == 0;
        if (made) { pthread_join(thread, nullptr); return job.status; }
        munmap(base, size);
    }
    // No memory for that. Use the ordinary stack.
    rlimit most;
    const size_t all = getrlimit(RLIMIT_STACK, &most) || most.rlim_cur > (size_t(1)<<30) ? size_t(8)<<20 : size_t(most.rlim_cur);
    stackRoom = all < size_t(1)<<20 ? 0 : all/4*3;
    launched(&job);
    return job.status;
}
inline bool stackSpent() {
    // The guard is off when no program is running, as in a library.
    return stackTop && stackTop-static_cast<const char *>(__builtin_frame_address(0)) > ptrdiff_t(stackRoom);
}
`;
const streams = String.raw`
#include <cerrno>
#include <csignal>
#include <unistd.h>
// Send what was printed before waiting for input.
inline Answer readByte() {
    static unsigned char bytes[65536];
    static size_t at = 0, end = 0;
    if (at == end) {
        std::cout.flush();
        ssize_t n;
        do n = ::read(0, bytes, sizeof bytes); while (n < 0 && errno == EINTR);
        if (n < 0) return bad("ReadError");
        if (n == 0) return bad("EndOfFileError");
        at = 0; end = size_t(n);
    }
    return good(Z(static_cast<unsigned long>(bytes[at++])));
}
// Success means that the system took the whole line.
inline Answer writeInt(const Z &z) {
    if (!std::cout.flush()) return bad("WriteError");
    const Text s = z.get_str()+'\n';
    for (size_t at = 0; at < s.size();) {
        const ssize_t n = ::write(1, s.data()+at, s.size()-at);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return bad("WriteError");
        at += size_t(n);
    }
    return good(z);
}
`;

/* A program without a claim counts its steps if the ordinary rules do not see that it ends.
   Here it is worth asking for the whole proof: with one, nothing has to be counted. */
function sure(source) {
  const open = text => { try { return R.look(text).filter(f => f.service && !f.modifier); } catch (e) { if (!e?.diagnostic) throw e; return []; } };
  const lines = source.split('\n'), left = open(source);
  if (!left.length) return source;
  for (const f of left) lines[f.line-1] = lines[f.line-1].replace(/^(\s*)def\b/, '$1halt def');
  const text = lines.join('\n');
  try { return R.look(text).some(f => f.service) ? source : text; } catch (e) { if (!e?.diagnostic) throw e; return source; }
}
function emit(source, name = 'raptor_run', options = {}) {
  try {
    const compact=!!options.retryOnly;
    if(compact)options={retryOnly:true,tight:false,smart:false,sure:false,leap:false,lanes:false};
    // Write in the ranges that smart.js finds. The checker proves them again, and storage follows them.
    const settings = options.prove === false ? {prove:false} : {}, begun = Date.now();
    let ahead = null;
    if (options.prove !== false && options.sure !== false) source = sure(source);
    let functions, quick = null, told, direct = '';
    // The version for inputs of ordinary size. Its limits were proved, so it needs almost no tests.
    // Tests at the start do not count. A division that first asks how long its numbers are does.
    const tests = fns => {const code = fns.some(f=>f.resources?.groups) ? '' : specialize(fns, name);return code ? code.replace(/static inline bool[^]*?again:/g, '').split(/\) return false;|>> 32\) == 0|unsigned __int128/).length-1 : null};
    if (options.fast !== false && options.tight !== false && options.prove !== false) {
      let plain;try { plain = specialize.withContracts(R.take(source)); } catch (e) { if (!e?.diagnostic) throw e; told = e.took; }
      // Checking took a while, so the next searches will too. One of them starts now, in case it is needed.
      const slow = Date.now()-begun > 300, promised = plain ? R.promised(plain) : told, start = more => require('./ahead.js').start(source, {promised, ...more});
      // A complete checked lowering already covers the declared input domain.
      // Preserve that AST before optional narrowing can obscure a proven loop.
      if(plain?.length===1&&!plain[0].resources?.groups&&!plain[0].service){
        const probe={};
        const candidate=specialize(plain,name,false,probe);
        if(candidate&&probe.complete){direct=candidate;functions=plain}
      }
      const small = !direct && plain && slow && options.smart !== false && !require('./tight.js').sized(source, plain);
      if (small) ahead = start();
      quick = !direct && plain ? require('./tight.js').tight(source, plain, tests, slow ? start : null) : null;
      if (quick) {
        ahead?.stop();
        // The narrowed AST is checked again from source. Recover its own
        // explicit bounds before both the call guard and the word kernel.
        quick.functions = specialize.withContracts(quick.functions);
      }
      // Most numbers of the other version have no limit then, and a search for one takes long.
      if (quick) functions = plain;
      told = promised;
    }
    if (!functions && options.smart !== false && options.prove !== false) {
      const found = ahead?.wait() || require('./smart.js').find(source, {promised:told});
      if (found.changed) try { functions = R.compile(found.source, settings); } catch (e) { if (!e?.diagnostic) throw e; }
    }
    functions ??= compact ? R.take(source) : R.compile(source, settings);
    if(options.fast!==false&&options.prove!==false)functions=specialize.withContracts(functions);
    const reduced=!compact&&options.fast!==false&&options.prove!==false&&
      require('./static-output').reduceCalls(functions);
    if(reduced){
      functions=reduced.functions;
      quick=null;
    }
    const main = functions.at(-1);
    if (!/^raptor_[A-Za-z0-9_]{1,32}$/.test(name))
      return {ok:false, code:'ExportName', line:0, message:'Expected raptor_ followed by a short identifier.'};
    const refuse = (node, feature) => {
      throw {ok:false, code:'Backend', line:node.line, message:'Native backend does not support '+feature+'.'};
    };
    if (options.forever || options.fuel !== undefined) refuse(main, 'these options');

    const parallel=functions.some(f=>f.resources?.groups);
    const fast = compact || parallel || options.fast === false ? '' : direct || specialize(functions, name);
    const lists = !!fast && main.params.some(specialize.listed);
    const service = !!main.service, io = functions.some(f=>f.externalIO);
    if(compact&&(main.unit||main.fields||main.maybe||main.type!=='int'||
      main.params.some(p=>p.changed)||parallel||service||io||functions.some(f=>
        f.deep||f.usesFinite||f.mode!=='finite'||f.resources?.locks?.length||
        f.when||f.assertions.length||f.effectContract?.inferred?.length)))refuse(main,'compact retry');
    const out = [cliRuntime(compact)+(lists?arrays:'')+(service?limits:'')+(functions.some(f=>f.deep)?recursion:'')+(io?streams:''), quick ? specialize(quick.functions, name+'_t') : '', fast], names = new Map();
    // Never export a speculative small-input specialization as a packed ABI.
    const eligible = !compact && !parallel && !service && !io && options.fast !== false && options.prove !== false;
    const widths = eligible ? require('./width.js').plan(main) : null;
    const batch = widths && options.lanes !== false ? require('./lanes.js').emit(main,name) : null;
    if (batch) out.push(batch.code);
    let depth = 0, next = 0;
    const fresh = () => 'v' + next++;
    const line = s => out.push('    '.repeat(depth) + s);
    const open = s => { line(s + ' {'); ++depth; };
    const close = () => { --depth; line('}'); };
    // Every C++ long can carry this interval. Leave larger source literals
    // in decimal for GMP instead of depending on the target's word length.
    const small = x => options.fast !== false && x >= -2147483647n && x <= 2147483647n;
    const lit = x => small(x) ? 'Z('+x+'L)' : 'Z("' + BigInt(x).toString() + '", 10)';
    const type = p => p.type === 'int' ? 'Z' : /^int\[\d+\]$/.test(p.type) ? 'List' :
      /^text(?:\[\d+\])?$/.test(p.type) ? 'Text' : refuse(p, p.type);
    const declare = rhs => {
      const id = fresh();
      line('Answer ' + id + ' = ' + rhs + ';');
      return id;
    };
    function check(id) {
      line('if (!'+id+') return '+id+';');
      return id+'.value';
    }

    // Only the outside of an expression can be caught by match or ??.
    // A source ? always exits the function immediately, even inside a handler.
    function expr(e, env, outs = []) {
      // Borrow trusted inputs directly. Bind temporaries only for computed operands.
      const value = x => x.k === 'name' ? env.get(x.name).id : x.k === 'part' ? 'Span('+env.get(x.name).id+', '+env.get(x.top).id+')' :
        x.k === 'num' ? lit(x.v) : check(expr(x, env));
      switch (e.k) {
        case 'num': return declare('good('+lit(e.v)+')');
        case 'name': return declare('good('+env.get(e.name).id+')');
        case 'prop': {
          const a = expr(e.a, env);
          check(a);
          return a;
        }
        case 'index': return declare('lookup('+env.get(e.name).id+', '+value(e.index)+(e.top?', '+env.get(e.top).id:'')+')');
        case 'logic': {
          const result = expr(e.a, env);
          open('if ('+result+' && '+result+'.value '+(e.op==='and'?'!=':'==')+' 0)');
          line(result+' = '+expr(e.b, env)+';');
          close();
          return result;
        }
        case 'binary': {
          if (e.op === '??') {
            const result = expr(e.a, env);
            open('if (!'+result+')');
            line(result+' = '+expr(e.b, env)+';');
            close();
            return result;
          }
          if (options.fast !== false && ['+','-','*'].includes(e.op)) {
            // Fuse a bounded tree using GMP expression templates. One
            // operand at every node must remain a GMP expression, including
            // constant-only subtrees. Consume the expression in this same
            // statement to preserve the lifetime of all temporary operands.
            const fuse = (node, depth) => {
              if (!depth || node.k !== 'binary' || !['+','-','*'].includes(node.op))
                return value(node);
              const left = node.a.k === 'num' && small(node.a.v);
              const right = !left && node.b.k === 'num' && small(node.b.v);
              const a = left ? '('+node.a.v+'L)' : fuse(node.a, depth-1);
              const b = right ? '('+node.b.v+'L)' : fuse(node.b, depth-1);
              return '('+a+' '+node.op+' '+b+')';
            };
            return declare('good('+fuse(e,6)+')');
          }
          // A normalized positive remainder is exactly floor division's
          // nonnegative remainder, even for a negative dividend.
          const m=e.b.k==='num'?e.b.v:0n;
          if (e.op==='%' && m>0n && small(m) && e.a.k==='binary' && e.a.op==='+' &&
              e.a.b.k==='num' && e.a.b.v===m && e.a.a.k==='binary' && e.a.a.op==='%' &&
              e.a.a.b.k==='num' && e.a.a.b.v===m) {
            const dividend=value(e.a.a.a);
            return declare('good(Z(mpz_fdiv_ui('+dividend+'.get_mpz_t(), '+m+'UL)))');
          }
          const a = value(e.a), b = value(e.b);
          if (e.op === '/' || e.op === '%') return declare('divide('+a+', '+b+', '+(e.op==='%')+')');
          if (!['+', '-', '*', '==', '!=', '<', '>', '<=', '>='].includes(e.op)) refuse(e, e.op);
          return declare('good('+a+' '+e.op+' '+b+')');
        }
        case 'call': {
          if (e.name === 'error') return declare('bad('+JSON.stringify(e.args[0].name)+')');
          const args = e.args.map(value), joined = [...args, ...outs].join(', ');
          if (e.name === 'parse_int') return declare('decimal('+joined+')');
          if (e.name === 'len') return declare('good(Z('+joined+'.size()))');
          if (['bits','sbits'].includes(e.name)) return declare('good(bitCount('+joined+', '+(e.name==='sbits')+'))');
          if (e.name === 'read_byte') return declare('readByte()');
          if (e.name === 'write_int') return declare('writeInt('+joined+')');
          if (['min','max'].includes(e.name)) return declare('good('+(compact ? e.name+'imum' : 'std::'+e.name)+'('+joined+'))');
          if (!names.has(e.name)) refuse(e, e.name);
          const callee = functions.find(f => f.name === e.name);
          if (!callee.service) return declare(names.get(e.name)+'('+joined+')');
          // Functions without a halting proof share one count of steps. No handler may catch the end of it.
          if (callee === current) line(step);
          const id = declare(names.get(e.name)+'('+[...args, ...outs, 'fuel'].join(', ')+')');
          line('if ('+id+'.error == "FuelExhausted") return '+id+';');
          return id;
        }
        default: refuse(e, e.k);
      }
    }

    function contract(p, id) {
      if (p.nonzero) line('if ('+id+' == 0) return bad("Invalid");');
      if (p.floor !== undefined) line('if ('+id+' < '+lit(p.floor)+') return bad("Invalid");');
      if (p.ceiling !== undefined) line('if ('+id+' > '+lit(p.ceiling)+') return bad("Invalid");');
      if (p.domain) line('if ('+id+' < '+lit(p.domain[0])+' || '+id+' > '+lit(p.domain[1])+') return bad("Invalid");');
    }
    let current, state, moved = false, reads = null, leaps = false;
    const step = 'if (fuel-- == 0) return bad("FuelExhausted");';
    // Does any expression or nested statement here mention the name?
    const mentions = (e, n) => !!e && ((['name','index','part'].includes(e.k) && e.name === n) || e.top === n ||
      mentions(e.a,n) || mentions(e.b,n) || mentions(e.index,n) || !!e.args?.some(x=>mentions(x,n)));
    const touches = (s, n) => s.name === n || s.from === n || mentions(s.e,n) || mentions(s.index,n) ||
      [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)].some(b=>b?.some(x=>touches(x,n)));
    // A copy can steal the digits of a local whose next use is a full
    // overwrite in this block, or which goes out of scope before any use.
    function dead(name, body, at, own) {
      for (const s of body.slice(at+1)) {
        if (s.k==='set' && !s.parallel && s.name===name) return !mentions(s.e,name);
        if (touches(s,name)) return false;
      }
      return own.has(name);
    }
    /* Trips that can be taken together (leap.js) come before the loop. They only move its
       variables on to a later trip. The loop then still asks its own test. */
    function hop(s, env) {
      const l = Leap.leap(s), id = n => env.get(n)?.id;
      if (!l || [l.counter, ...l.state.filter(n => n[0] !== '^')].some(n => !id(n) || env.get(n).slice) || !small(l.step) || l.rows.some(r => r.some(p => p.some(c => !small(c))))) return;
      const k = l.state.length, trips = fresh(), x = fresh(), i = id(l.counter), to = l.bound.k === 'num' ? lit(l.bound.v) : id(l.bound.name);
      leaps = true;
      open('');
      line('const uint64_t '+trips+' = tripsLeft('+i+', '+to+', '+l.step+'L, '+(l.op.length === 2)+');');
      const wide = l.same ? '' : ' && '+trips+' < (uint64_t(1) << 40) && '+i+' > Z(-(1L << 62)) && '+i+' < Z(1L << 62) && '+to+' > Z(-(1L << 62)) && '+to+' < Z(1L << 62)';
      open('if ('+trips+' >= '+(options.leap || (l.same ? 64 : k === 1 ? 512 : 2048))+wide+')');
      line('Z '+x+'['+k+'] = {'+l.state.map(n => n[0] !== '^' ? id(n) : n === '^0' ? 'Z(1L)' : 'Z('+Array(Number(n.slice(1))).fill(i).join(' * ')+')').join(', ')+'};');
      const back = () => {
        for (const n of l.moved) line('mpz_swap('+id(n)+'.get_mpz_t(), '+x+'['+l.state.indexOf(n)+'].get_mpz_t());');
        line(i+' += Z('+l.step+'L) * Z(static_cast<unsigned long>('+trips+'));');
      };
      if (l.same) {
        const m = fresh();
        line('Z '+m+'['+k*k+'] = {'+l.rows.flat().map(p => 'Z('+(p[0] || 0n)+'L)').join(', ')+'};');
        line('leapSame<'+k+'>('+m+', '+x+', '+trips+');');
        back();
      } else {
        const f = fresh(), t = fresh(), m = fresh();
        open('const auto '+f+' = [](int64_t '+t+', int64_t *'+m+')');
        l.rows.flat().forEach((p, at) => {
          // c0 + t * (c1 + t * (c2 + ...)), and false if that needs more than a word
          const cell = m+'['+at+']';
          line(cell+' = '+(p.at(-1) || 0n)+'L;');
          for (const c of p.slice(0,-1).reverse()) line('if (__builtin_mul_overflow('+cell+', '+t+', &'+cell+') || __builtin_add_overflow('+cell+', '+c+'L, &'+cell+')) return false;');
        });
        line('return true;');
        out.push('    '.repeat(--depth)+'};');
        open('if (leapTree<'+k+'>('+f+', '+x+', '+i+'.get_si(), '+l.step+', '+trips+'))');
        back();
        close();
      }
      close();
      close();
    }
    function block(body, scope) {
      const env = new Map(scope), own = new Set();
      const vec = compact ? 'Cells<' : 'std::vector<';
      for (let at=0;at<body.length;at++) {
        const s=body[at];
        if (RC.emitOp(s, env, fresh, line)) continue;
        if(s.parallel){
          // The checker restricts sections to separate scalar assignments,
          // disjoint after alias resolution. No error exit can leave this block.
          const pure=e=>{
            if(e.k==='name')return env.get(e.name).id;
            if(e.k==='num')return lit(e.v);
            if(e.k==='binary'&&['+','-','*'].includes(e.op))
              return '('+pure(e.a)+' '+e.op+' '+pure(e.b)+')';
            refuse(e,'parallel expressions with effects');
          };
          let end=at+1;
          while(end<body.length && body[end].parallel===s.parallel)end++;
          line('#pragma omp parallel sections num_threads('+ (end-at) +')');
          open('');
          for(const op of body.slice(at,end)){
            line('#pragma omp section');open('');
            for(const rank of op.locks||[])line('std::lock_guard<std::mutex> guard'+rank+'(rank'+rank+');');
            line(env.get(op.name).id+' = '+pure(op.e)+';');
            close();
          }
          close();at=end-1;continue;
        }
        if (s.k === 'return' && s.e.k === 'call' && s.e.name === current.name) {
          // A tail call: every argument first, then the step, then the parameters together.
          const next = s.e.args.map((e,i) => {
            if (open_(current, current.params[i])) return null;   // always the same one
            const id = fresh(), list = env.get(current.params[i].name).slice;
            if (list && type(current.params[i]) === 'Text' && !(e.k === 'name' && env.get(e.name).input)) refuse(s, 'a tail call with a text of its own');
            if (list && moved && type(current.params[i]) === 'List') {
              // An array of this round has to outlive it, and one that came in keeps its owner.
              const at = e.k === 'name' && env.get(e.name).input ? state.indexOf(env.get(e.name).id) : -1;
              if (at >= 0) line('auto '+id+'_own = own'+state[at]+';');
              else line('auto '+id+'_own = std::make_shared<List>('+(e.k === 'part' ? env.get(e.name).id+'.begin(), '+env.get(e.name).id+'.begin() + '+env.get(e.top).id+'.get_ui()' : env.get(e.name).id)+');');
              line('const Span '+id+(at >= 0 ? ' = '+env.get(e.name).id : '(*'+id+'_own)')+';');
              return id;
            }
            line(list ? 'const auto '+id+' = '+env.get(e.name).id+';' : 'Z '+id+' = '+(e.k === 'name' ? env.get(e.name).id : check(expr(e, env)))+';');
            return id;
          });
          if (current.service) line(step);
          next.forEach((id,i) => { if (id === null) return; line(state[i]+' = std::move('+id+');'); if (moved && type(current.params[i]) === 'List') line('own'+state[i]+' = std::move('+id+'_own);'); });
          line('goto again;');
          continue;
        }
        if (s.k === 'while' || s.k === 'forever') {
          if (s.k === 'while' && !current.service && options.leap !== false) hop(s, env);
          open('for (;;)');
          if (s.k === 'while') {
            const predicate = check(expr(s.e, env));
            line('if ('+predicate+' == 0) break;');
          }
          if (current.service) line(step);
          block(s.body, env);
          close();
          continue;
        }
        if (s.k === 'for') {
          const i = fresh(), id = fresh();
          const from = s.from && env.get(s.from).id;
          open('for (size_t '+i+' = 0; '+i+' < '+(from ? from+'.size()' : s.count)+'; ++'+i+')');
          line('const Z '+id+' = '+(from ? 'item('+from+', '+i+')' : lit(s.start)+' + '+i)+';');
          block(s.body, new Map(env).set(s.name, {id}));
          close();
          continue;
        }
        if (s.k === 'print') {
          if(compact)refuse(s,'print in a compact retry');
          const payload = s.e ? check(expr(s.e, env)) : JSON.stringify(s.text);
          line("if (!(std::cout << "+payload+" << '\\n')) return bad(\"WriteError\");");
          continue;
        }
        if (s.k === 'array') {
          const value = check(expr(s.e, env)), id = fresh();
          if (s.rc) {
            if(compact)refuse(s,'shared array retry');
            line('auto '+id+' = std::make_shared<List>('+(s.grows?'':s.exact+', '+value)+');');
            env.set(s.name, {owner:id, id:'(*'+id+')', decl:s, slice:true, storage:'List', room:s.grows && s.exact});
            continue;
          }
          const cell = s.cells && !lent(current.body, s.name) ? specialize.cell(s) : null;
          // A speculative word representation covers only a subset of a
          // wide cell's values. This path must preserve the entire domain.
          const kept = cell?.partial ? null : cell;
          // A list takes room as it grows, so that a new one costs nothing.
          // A function that calls itself gets the whole room, because it may fill any part of it.
          const grows = s.grows && !whole(current.body, s.name, functions);
          if (grows) line((kept ? vec+kept.type+'> ' : 'List ')+id+';');
          else if (kept) {
            // A blank array's zero-filled backing store is not a declared
            // initializer. Its first actual writes are checked below.
            if (!s.blank) contract({domain:[kept.lo,kept.hi]}, value);
            line(vec+kept.type+'> '+id+'('+s.exact+', '+(kept.type[0] === 'u' ? kept.type+'('+value+'.get_ui())' : kept.type+'('+value+'.get_si())')+');');
          } else line('List '+id+'('+s.exact+', '+value+');');
          env.set(s.name, {id, decl:s, slice:true, kept, room:grows && s.exact});
          continue;
        }
        if (s.k === 'unpack') {
          const ids = s.names.map(name => {
            const id = fresh();line('Z '+id+';');env.set(name, {id});return id;
          });
          check(expr(s.e, env, ids));
          continue;
        }
        if (s.k === 'return' && s.e.k === 'record') {
          s.e.args.forEach((x, i) => {
            const v = check(expr(x, env)), f = current.fields[i];
            if (f.domain || f.nonzero) contract(f, v);
            line('out'+i+' = '+v+';');
          });
          line('return good(0);');
          continue;
        }
        if (s.k === 'put') {
          const value = check(expr(s.e, env)), at = check(expr(s.index, env)), {id, kept, room} = env.get(s.name);
          line('if ('+at+' < 0 || '+at+' >= '+(room || id+'.size()')+') return bad("OutOfBounds");');
          RC.writable(s, env, line);
          if (room) line('if ('+at+' >= '+id+'.size()) '+id+'.resize('+at+'.get_ui() + 1);');
          if (kept) { contract({domain:[kept.lo,kept.hi]}, value); line('keep('+id+', '+at+'.get_ui(), '+value+');'); }
          else line(id+'['+at+'.get_ui()] = std::move('+value+');');
          continue;
        }
        if (!['let','var','set','if','match','return'].includes(s.k)) refuse(s, s.k);
        if (s.flow || s.type && s.type !== 'int') refuse(s, 'fixed-width arithmetic');
        const source = s.e.k==='name' && s.k!=='return' && s.k!=='match' && s.k!=='if' ? env.get(s.e.name) : null;
        if (source && !source.slice) {
          const target = s.k==='set' ? env.get(s.name) : null, id = source.id;
          contract(target ? target.decl : s, id);
          const steal = source.decl && source.local && s.e.name!==s.name && dead(s.e.name, body, at, own);
          const value = steal ? 'std::move('+id+')' : id;
          if (target) line(target.id+' = '+value+';');
          else {
            const copy = fresh();
            line('Z '+copy+' = '+value+';');
            env.set(s.name, {id:copy, decl:s, local:true});own.add(s.name);
          }
          continue;
        }
        const result = expr(s.e, env);
        if (s.act) { check(result); continue; }
        if (s.k === 'return') {
          if (current.domain || current.nonzero) contract(current, check(result));
          line('return '+result+';');
        } else if (s.k === 'match') {
          let branch = 'if';
          for (const arm of s.arms) {
            const ok = arm.tag === 'Ok';
            const cond = ok ? result : arm.tag === '_' ? '!'+result : result+'.error == '+JSON.stringify(arm.tag);
            open(branch+' ('+cond+')');
            branch = 'else if';
            block(arm.body, ok ? new Map(env).set(arm.name, {id:result+'.value'}) : env);
            close();
          }
          line('else return bad("Internal");');
        } else {
          const value = check(result);
          if (s.k === 'if') {
            open('if ('+value+' != 0)'); block(s.yes, env); close();
            if (s.no.length) { open('else'); block(s.no, env); close(); }
          } else if (s.k === 'set') {
            const target = env.get(s.name);
            contract(target.decl, value);
            line(target.id+' = std::move('+value+');');
          } else {
            contract(s, value);
            const id = fresh();
            line('Z '+id+' = std::move('+value+');');
            env.set(s.name, {id, decl:s, local:true});own.add(s.name);
          }
        }
      }
    }

    for (const f of functions) {
      current = f;
      if(f.usesFinite||f.type==='text')refuse(f,'text results or floating-point adapters');
      if (f.flow || (!f.unit && !f.fields && f.type !== 'int')) refuse(f, 'fixed-width arithmetic');
      const fn = f === main ? name : name+'_helper'+names.size;
      const env = new Map();
      // The arrays that the program was given stay as they were. It changes a copy, and the calls of itself change the same one.
      const own = f === main && f.params.some(p => p.changed || f.deep && type(p) === 'List');
      const args = f.params.map(p => {
        if (p.flow) refuse(f, 'fixed-width arithmetic');
        const id = fresh(), t = type(p);
        env.set(p.name, {id, decl:p, slice:t !== 'Z', ...open_(f, p) ? {room:p.exact} : {}});
        if (open_(f, p)) return 'List &'+id;
        // Functions inside the program borrow the elements. Only main has a list of its own.
        return t === 'List' && (f !== main || own) ? 'Span '+id : 'const '+t+' &'+id;
      });
      const outer = fast && f === main ? name+'_exact' : fn, bodyName = own ? outer+'_own' : outer;
      if (f.fields) args.push(...f.fields.map((_, i) => 'Z &out'+i));
      const ids = f.params.map(p => env.get(p.name).id);
      if (f.service) args.push(f !== main || f.deep ? 'uint64_t &fuel' : 'uint64_t fuel');
      open('static Answer '+bodyName+'('+args.join(', ')+')');
      if (f.deep) { names.set(f.name, bodyName); line('if (stackSpent()) exhausted();'); }
      // Does a tail call here pass on an array that this function made?
      moved = (function local(b) {return b.some(s => s.k === 'return' && s.e?.k === 'call' && s.e.name === f.name && s.e.args.some((e, i) => type(f.params[i]) === 'List' && !(e.k === 'name' && f.params.some(p => p.name === e.name))) ||
        [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)].some(b => b && local(b)));})(f.body);
      if (f.params.length && callsItself(f)) {
        // Tail calls overwrite the parameters, so they need cells of their own.
        state = f.params.map(p => {
          const v = env.get(p.name), id = fresh();
          if (v.room) return v.id;
          line(v.slice ? (type(p) === 'List' ? 'Span ' : 'std::reference_wrapper<const Text> ')+id+' = '+v.id+';' : 'Z '+id+' = '+v.id+';');
          if (moved && type(p) === 'List') line('std::shared_ptr<List> own'+id+';');
          env.set(p.name, {...v, id:v.slice && type(p) !== 'List' ? id+'.get()' : id, input:v.slice});
          return id;
        });
      } else state = [];
      if (callsItself(f)) out.push('again:');
      for (const p of f.params) {
        const {id, slice} = env.get(p.name);
        contract(p, id);
        if (slice && p.type !== 'text') {
          if (p.exact && !open_(f, p)) line('if ('+id+'.size() != '+p.exact+') return bad("Invalid");');
          line('if ('+id+'.size() > '+p.type.match(/\d+/)[0]+') return bad("Capacity");');
          // The callers inside this program have proved that the elements fit.
          if (p.cells && f === main) line('for (const Z &x : '+id+') if (x < '+lit(p.cells.domain[0])+' || x > '+lit(p.cells.domain[1])+') return bad("Invalid");');
        }
      }
      for (const s of f.requires) line('if ('+check(expr(s.e, env))+' == 0) return bad("Invalid");');
      for(const rank of f.resources?.locks||[])line('std::mutex rank'+rank+';');
      if(compact && callsItself(f) && f.params.some(p=>p.type!=='int'))refuse(f,'recursive array retry');
      block(RC.lower(f), env);
      line(f.unit ? 'return good(0);' : 'return bad("Internal");');
      close();
      names.set(f.name, fn);
      if (own) {
        const copies = [];
        open('static Answer '+outer+'('+args.map((a, i) => a.startsWith('Span ') ? 'const List &'+ids[i] : a).join(', ')+')');
        const passed = f.params.map((p, i) => {if (!p.changed) return ids[i];const id = fresh();line('List '+id+' = '+ids[i]+';');return id;});
        line('return '+bodyName+'('+[...passed, ...(f.fields || []).map((_, i) => 'out'+i), ...f.service ? ['fuel'] : []].join(', ')+');');
        close();
        for (const [i, a] of args.entries()) if (a.startsWith('Span ')) args[i] = 'const List &'+ids[i];
      }
      if (f === main) {
        const exact = outer+'('+[...ids,...service?['fuel']:[]].join(', ')+')';
        function gate(success, stopped) {
          if (!fast) return;
          // On non-LP64 systems avoid narrowing through GMP's long interface.
          line('#if LONG_MAX == INT64_MAX && LONG_MIN == INT64_MIN');
          const array = main.params.map(p => type(p) !== 'Z'), one = xs => xs.filter((_, i) => !array[i]);
          const wide = main.params.map((p, i) => !array[i] && specialize.unsigned(p)), guards = one(ids.map((id, i) => id+(wide[i] ? '.fits_ulong_p()' : '.fits_slong_p()')));
          // The pointer to an array, and its length if the function takes any.
          const point = (p, id) => type(p) === 'Text' ? ['reinterpret_cast<const uint8_t *>('+id+'.data())', ...p.exact ? [] : ['int64_t('+id+'.size())']] : p.exact ? [id+'.data()'] : [id+'.data()', 'int64_t('+id+'.size())'];
          open('if ('+(guards.join(' && ') || 'true')+')');
          line((specialize.unsigned(main) ? 'uint64_t' : 'int64_t')+' result;');
          if (service) line('bool spent = false;');
          if (service) line('uint64_t left = fuel;');
          // Each attempt changes an array of its own, so that the next one starts from the input again.
          const copy = (id, t) => {const to = fresh();line('std::vector<'+t+'> '+to+' = '+id+';');return to;};
          const values = () => [...ids.flatMap((id, i) => array[i] ? point(main.params[i], main.params[i].changed ? copy(id, specialize.cell(main.params[i]).type) : id) : [id+(wide[i] ? '.get_ui()' : '.get_si()')]), ...service?['left','&spent']:[], '&result'];
          if (quick) {
            // The same steps in the same order, so a spent limit is an answer here too.
            const own = quick.functions.at(-1), whole = specialize.unsigned(own) !== specialize.unsigned(main);
            const small = one(own.params.map((p, i) => {
              // Never write an arbitrary-precision source endpoint as a
              // machine literal. Both the caller and callee must represent it.
              const cap = wide[i] && specialize.unsigned(p) ? (1n<<64n)-1n : (1n<<63n)-1n;
              const hi = p.domain?.[1] ?? cap;
              const limit = hi<cap ? hi : cap;
              // Keep small unsigned magnitudes in the plain decimal form
              // reviewed by the batch ABI extractors. Larger bounds need width.
              if (limit < -(1n<<63n)) return 'false';
              const literal = limit>=0n && limit<=2147483647n ? String(limit) : specialize.lit(limit);
              return ids[i]+(wide[i] ? '.get_ui()' : '.get_si()')+' <= '+literal;
            }));
            // Arrays whose elements are small go into a smaller type.
            const held = ids.map((id, i) => {
              if (!array[i] || type(own.params[i]) === 'Text') return id;
              const a = specialize.cell(main.params[i]), b = specialize.cell(own.params[i]);
              if (a.type === b.type && a.lo === b.lo && a.hi === b.hi) return own.params[i].changed ? copy(id, a.type) : id;
              const to = fresh();line('std::vector<'+b.type+'> '+to+';');
              small.push('words<'+b.type+', '+a.type+'>('+id+', '+to+', '+a.type+'('+specialize.lit(b.lo)+'), '+a.type+'('+specialize.lit(b.hi)+'))');
              return to;
            });
            const args = held.flatMap((id, i) => array[i] ? point(own.params[i], id) : [id+(wide[i] ? '.get_ui()' : '.get_si()')]).concat(service ? ['left','&spent'] : []);
            if (service && quick.moved) small.unshift('fuel == stepLimit');
            open('if ('+(small.join(' && ') || 'true')+')');
            if (whole) line((specialize.unsigned(own) ? 'uint64_t' : 'int64_t')+' answer;');
            open('if ('+name+'_t_try('+[...args, whole ? '&answer' : '&result'].join(', ')+'))');
            if (whole) line('result = answer;');
            line(success);
            close();
            if (service) { line('if (spent) return '+stopped+';'); line('left = fuel;'); }
            close();
          }
          { const given = values().join(', '); open('if ('+name+'_try('+given+'))'); }
          line(success);
          close();
          if (service) line('if (spent) return '+stopped+';');
          close();
          line('#endif');
        }
        if (lists) {
          // Words where they fit, for arrays that are here already and for main, which reads them so.
          const kinds = main.params.map(p => type(p) === 'List' ? specialize.cell(p) : null), limit = c => c.type+'('+specialize.lit(c.lo)+'), '+c.type+'('+specialize.lit(c.hi)+')';
          const cap = (p, id) => p.exact ? id+'.size() == '+p.exact : id+'.size() <= '+p.type.match(/\d+/)?.[0];
          open(emit.wordEntry+'static bool '+name+'_words('+[...args.map((a, i) => kinds[i] ? 'const std::vector<'+kinds[i].type+'> &'+ids[i] : a), 'Answer &answered'].join(', ')+')');
          gate('answered = good(Z(static_cast<'+(specialize.unsigned(main) ? 'unsigned ' : '')+'long>(result))); return true;', '(answered = bad("FuelExhausted"), true)');
          line('return false;');
          close();
          open('static Answer '+name+'('+args.join(', ')+')');
          const held = ids.map((id, i) => {if (!kinds[i]) return id;const to = fresh();line('std::vector<'+kinds[i].type+'> '+to+';');return to;});
          const tests = main.params.flatMap((p, i) => type(p) === 'Z' || p.type === 'text' ? [] : [cap(p, ids[i]), ...kinds[i] ? ['words<'+kinds[i].type+'>('+ids[i]+', '+held[i]+', '+limit(kinds[i])+')'] : []]);
          line('Answer answered;');
          line('if ('+[...tests, name+'_words('+[...held, ...service ? ['fuel'] : [], 'answered'].join(', ')+')'].join(' && ')+') return answered;');
          line('return '+exact+';');
          close();
          reads = {kinds, limit, cap, exact:ids => outer+'('+ids.join(', ')+')'};
        } else if (fast) {
          open('static Answer '+name+'('+args.join(', ')+')');
          gate('return good(Z(static_cast<'+(specialize.unsigned(main) ? 'unsigned ' : '')+'long>(result)));', 'bad("FuelExhausted")');
          line('return '+exact+';');
          close();
        }
        // The caller owns the output. Aliasing an input is safe: every
        // read (including a GMP retry) finishes before the commit below.
        open('static inline Tag '+name+'_into('+[...args,'Z& destination'].join(', ')+')');
        if (!lists) gate((specialize.unsigned(main) ? 'mpz_set_ui(destination.get_mpz_t(), static_cast<unsigned long>(result))' : 'mpz_set_si(destination.get_mpz_t(), static_cast<long>(result))')+'; return {};', '"FuelExhausted"');
        line('Answer fallback = '+(lists ? name+'('+[...ids,...service?['fuel']:[]].join(', ')+')' : exact)+';');
        line('if (!fallback) return fallback.error;');
        line('mpz_swap(destination.get_mpz_t(), fallback.value.get_mpz_t());');
        line('return {};');
        close();
      }
    }

    // GCC optimizes main for size because it runs once. The kernel is often
    // inlined here, where that would turn constant division into idiv.
    line('__attribute__((hot))');
    const deep = functions.some(f => f.deep);
    open(deep ? 'static int program(int argc, char **argv)' : 'int main(int argc, char **argv)');
    line('guardHost();');
    if (io) line('std::signal(SIGPIPE, SIG_IGN);');
    if (service) {
      const n = main.params.length+1;
      line('if (argc != '+n+' && argc != '+(n+1)+') return report("Arity");');
      line('uint64_t fuel = stepLimit;');
      line('if (argc == '+(n+1)+' && !readLimit(argv['+n+'], fuel)) return report("Policy");');
    } else line('if (argc != '+(main.params.length+1)+') return report("Arity");');
    if (reads) {   // straight into words. What does not fit is read again below.
      const held = main.params.map((p, i) => {
        const id = fresh(), raw = 'argv['+(i+1)+']', c = reads.kinds[i];
        line(c ? 'std::vector<'+c.type+'> '+id+';' : type(p) === 'Z' ? 'const Answer '+id+' = decimal('+raw+');' : 'const Text '+id+'('+raw+');');
        return {id, use:type(p) === 'Z' ? id+'.value' : id, test:type(p) === 'Z' ? ['bool('+id+')'] : p.type === 'text' ? [] : c ? ['readWords<'+c.type+'>('+raw+', '+id+', '+p.type.match(/\d+/)[0]+', '+reads.limit(c)+')', ...p.exact ? [reads.cap(p, id)] : []] : [reads.cap(p, id)]};
      });
      line('Answer quick;');
      open('if ('+[...held.flatMap(h => h.test), name+'_words('+[...held.map(h => h.use), ...service ? ['fuel'] : [], 'quick'].join(', ')+')'].join(' && ')+')');
      line('if (!quick) return report(quick.error);');
      line("std::cout << quick.value << '\\n';");
      line('return std::cout.flush() ? 0 : report("WriteError");');
      close();
    }
    const inputs = main.params.map((p, i) => {
      const id = fresh(), raw = 'argv['+(i+1)+']', t = type(p);
      if (t === 'Z') {
        line('Answer '+id+' = decimal('+raw+');');
        line('if (!'+id+') return report('+id+'.error);');
        return id+'.value';
      }
      if (t === 'Text') line('Text '+id+'('+raw+');');
      else {
        line('List '+id+';');
        line('if (Tag err = readList('+raw+', '+id+', '+p.type.match(/\d+/)[0]+', '+!!p.exact+'); !err.empty()) return report(err);');
      }
      return id;
    });
    // Keep the exact invocation for every miss, including large integers.
    const table=main.unit&&!service&&options.fast!==false&&options.prove!==false&&
      require('./static-output').family(functions,true);
    if(table){
      const x=inputs[0];
      open('if ('+x+' >= 0 && '+x+' <= '+table.axes[0][1]+')');
      line(table.data);
      line('const auto row = '+x+'.get_ui();');
      line('std::cout.write('+table.pointer+', '+table.size+');');
      line('return std::cout.flush() ? 0 : report("WriteError");');
      close();
    }
    if (service) inputs.push('fuel');
    line('Answer result = '+(reads ? reads.exact(inputs) : name+'('+inputs.join(', ')+')')+';');
    line('if (!result) return report(result.error);');
    if(compact)line('return writeResult(result.value);');
    else {
      if (!main.unit) line("std::cout << result.value << '\\n';");
      line('return std::cout.flush() ? 0 : report("WriteError");');
    }
    close();
    if (deep) out.push('int main(int argc, char **argv) { return onLargeStack(program, argc, argv); }');
    if (leaps) out[0] += Leap.runtime;
    const frozen=table?.frozen||reduced?.frozen;
    if(table&&reduced)frozen.constant_calls=reduced.frozen;
    return {ok:true,...(frozen?{frozen}:{}), fast:compact||!!fast, parallel, service, widths, lanes:batch?.info||null, code:out.join('\n')+'\n'};
  } catch (e) {
    if (e && e.code && (e.diagnostic || e.ok === false)) return {ok:false, code:e.code, line:e.line, message:e.message};
    throw e;
  }
}
// Is this array passed to a function? That expects a list of integers of any size.
function lent(body, name) {
  const walk = x => Array.isArray(x) ? x.some(walk) : !!x && typeof x === 'object' &&
    (x.k === 'call' && x.name !== 'len' && x.args.some(a => ['name','part'].includes(a.k) && a.name === name) || Object.values(x).some(walk));
  return walk(body);
}
// Does a function get all of this storage, and not only the part that is filled or a list that it fills?
function whole(body, name, functions) {
  const walk = x => Array.isArray(x) ? x.some(walk) : !!x && typeof x === 'object' &&
    (x.k === 'call' && x.name !== 'len' && x.args.some((a, i) => {
      if (a.k !== 'name' || a.name !== name) return false;
      const f = functions.find(f => f.name === x.name);
      return !f || !open_(f, f.params[i]);
    }) || Object.values(x).some(walk));
  return walk(body);
}
// The checker allows a self-call only as a whole return statement.
// The list of the caller that a function fills with its result. It grows as it is filled.
function open_(f, p) { return !!p.out && !f.gives.exact; }
function callsItself(f) {
  const within = b => b.some(s => s.k === 'return' && s.e.k === 'call' && s.e.name === f.name ||
    [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)].some(x => x && within(x)));
  return within(f.body);
}
// Keep independently callable word entries on cache-line boundaries.
// A packed library can otherwise move unrelated hot paths across a line
// whenever a neighboring function changes size. The adapter must apply
// this attribute to its exported symbol when the kernel is inlined.
emit.wordEntry = '__attribute__((aligned(64))) ';
module.exports = emit;
