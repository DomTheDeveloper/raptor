'use strict';
// Read once per compiler process. core/build.py binds this setting to
// compiler receipts and rebuilds when the selected experiments change.
const setting = typeof process === 'undefined' ? '' :
  process.env?.RAPTOR_EXPERIMENTAL_FOLDS || '';
const options = new Set(setting.split(',').map(s=>s.trim()).filter(Boolean));
const names = ['blocks','span','digits','buckets','carry'];
for(const option of options)
  if(option!=='all'&&!names.includes(option))
    throw new Error('Unknown RAPTOR_EXPERIMENTAL_FOLDS option '+option);
module.exports = Object.freeze(Object.fromEntries(names.map(name=>
  [name, options.has(name)||options.has('all')])));
