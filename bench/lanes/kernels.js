'use strict';
const E = require('../../certified/src/engine');
const Lanes = require('../../certified/src/lanes');

// The same checked Raptor programs drive the VM differential test and timings.
module.exports = function* kernels() {
  for (const bits of [8, 16, 32]) {
    for (const pattern of ['add', 'average', 'wrap_add', 'clamp_add']) {
      const policy = pattern.includes('_') ? pattern.split('_')[0] + ' ' : '';
      const input = policy + 'u' + bits;
      const output = pattern === 'add' ? 'u' + (2 * bits) : input;
      const expr = pattern === 'average' ? '(a + b) / 2' : 'a + b';
      const source = `def f(a: ${input}, b: ${input}) -> ${output}:\n    return ${expr}\n`;
      const name = 'raptor_' + pattern + bits;
      const fns = E.compile(source), batch = Lanes.emit(fns.at(-1), name, {external: true});
      if (!batch) throw Error('Batch lowering declined ' + source);
      yield {source, fns, name, bits, pattern, ...batch};
    }
  }
};
