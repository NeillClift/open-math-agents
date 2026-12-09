// Exact checks for census-coupled-echo.md. Run with node census_coupled_echo.js.
'use strict';
const assert = require('node:assert/strict');

function append(values, a, b) {
  const sum = values[a] + values[b];
  assert(sum > values[values.length - 1]);
  values.push(sum);
  return values.length - 1;
}

function block(values, steps, start, leaf) {
  const [e, q, d] = steps;
  function double(start, count) {
    let index = start;
    for (let i = 0; i < count; i++) index = append(values, index, index);
    return index;
  }
  const p = double(start, e);
  const b = append(values, p, leaf);
  const z = double(p, q);
  const t = append(values, z, b);
  const w = double(t, d);
  return [append(values, w, b), w];
}

function forms([e, q, d]) {
  const power = k => 1n << BigInt(k);
  const base = power(e + q + d);
  return [base + (power(e) + 1n) * (power(d) + 1n),
          base + (power(e) + 1n) * power(d),
          base + power(e) * (power(d) + 1n)];
}

function chain(first, second) {
  const values = [1n];
  const [u, w] = block(values, first, 0, 0);
  const splice = append(values, u, w);
  block(values, second, splice, u);
  return values;
}

const triples = [];
for (let e = 1; e <= 5; e++) for (let q = 2; q <= 6; q++) {
  for (let d = 1; d <= 5; d++) triples.push([e, q, d]);
}
let high = 0, examined = 0;
for (const left of triples) for (const right of triples) {
  const [h1, r1] = forms(left), [h2, , l2] = forms(right);
  const n = h1*h2 + r1*l2;
  const m = [...left, ...right].reduce((a,b) => a+b);
  const values = chain(left, right);
  assert.equal(values.length - 1, m + 7);
  assert.equal(values[values.length - 1], n);
  const ceil = (n - 1n).toString(2).length - m;
  const pop = n.toString(2).replace(/0/g, '').length;
  assert(pop <= 2 ** (7-ceil));
  if (ceil === 3) { high++; assert(pop <= 14); }
  examined++;
}
assert.equal(chain([2,2,1], [2,2,1]).at(-1), 4057n);
console.log(`${examined} paired physical chains, ${high} with normalized mass above 4.`);
