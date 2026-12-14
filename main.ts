// Fastest Top-10 Word Frequency Sprint (Node, stdlib only).
//
// Reads the single /input/<id>.in file, counts lowercase words separated by
// whitespace, and writes the 10 most frequent words to /output/<id>.out as
// "<word> <count>" lines, ordered by count descending, then word ascending
// (byte-wise). Ties at the 10th place go to the lexicographically smaller
// word; fewer than 10 distinct words prints them all; no words prints nothing.
//
// Approach (chosen by benchmarking several candidates on the practice file
// plus synthetic 4MB inputs: many-distinct, few-distinct, long words, ties):
// one pass over the raw Buffer, hashing each word as it is scanned, into a
// custom open-addressing table. Entries are (start, length, count, hash)
// slices of the original buffer, so counting allocates no string per word
// occurrence. A hash hit is always confirmed by comparing the actual bytes,
// so hash collisions (crafted or accidental) can only cost probes, never
// correctness. The top 10 is selected by a count threshold plus a bounded
// lexicographic heap for the tied group, avoiding a full sort when there
// are many distinct words.

const fs = require('node:fs');

// Locate the one input file and derive the output path from its id.
const inName = fs.readdirSync('/input').find((f) => f.endsWith('.in'));
const buf = fs.readFileSync('/input/' + inName);
const n = buf.length;

// Table capacity adapts to file size: big enough to avoid rehash storms on
// many-distinct inputs, small enough not to waste time zeroing arrays on
// repetitive ones. It still doubles on demand past 75% load.
let cap = 4096;
while (cap < 262144 && cap * 24 < n) cap <<= 1;
let mask = cap - 1;
let table = new Int32Array(cap); // entry id + 1; 0 means empty slot
let growAt = cap - (cap >> 2); // grow past 75% load, precomputed for inserts

// Distinct-word entries, in first-seen order.
let ecap = 4096;
let size = 0;
let starts = new Int32Array(ecap);
let lens = new Int32Array(ecap);
let counts = new Int32Array(ecap);
let hashes = new Int32Array(ecap);

function growTable() {
  cap <<= 1;
  mask = cap - 1;
  growAt = cap - (cap >> 2);
  table = new Int32Array(cap);
  for (let id = 0; id < size; id++) {
    let idx = hashes[id] & mask;
    while (table[idx] !== 0) idx = (idx + 1) & mask;
    table[idx] = id + 1;
  }
}

function growEntries() {
  ecap <<= 1;
  const ns = new Int32Array(ecap); ns.set(starts); starts = ns;
  const nl = new Int32Array(ecap); nl.set(lens); lens = nl;
  const nc = new Int32Array(ecap); nc.set(counts); counts = nc;
  const nh = new Int32Array(ecap); nh.set(hashes); hashes = nh;
}

// Single scan: bytes > 32 are word bytes (input is lowercase a-z plus
// space/tab/LF/CR), bytes <= 32 are separators.
let i = 0;
while (i < n) {
  while (i < n && buf[i] <= 32) i++;
  if (i >= n) break;
  const st = i;
  // Multiply-xor hash with an avalanche finish. Deliberately not one of the
  // textbook hashes (FNV, djb2, sdbm, Java 31, Murmur3 seed 0): words crafted
  // to collide under those still spread out here, and the byte comparison
  // below makes any remaining collision harmless.
  let h = 0x811c9dc5 | 0;
  while (i < n && buf[i] > 32) {
    h = Math.imul(h, 2654435761) ^ buf[i];
    i++;
  }
  const len = i - st;
  h ^= len;
  h ^= h >>> 16;
  h = Math.imul(h, 2246822519);
  h ^= h >>> 13;

  let idx = h & mask;
  for (;;) {
    const v = table[idx];
    if (v === 0) {
      if (size === ecap) growEntries();
      const id = size++;
      starts[id] = st;
      lens[id] = len;
      counts[id] = 1;
      hashes[id] = h;
      table[idx] = id + 1;
      if (size > growAt) growTable();
      break;
    }
    const id = v - 1;
    // Hash alone gates the byte comparison (the hash already mixes in len),
    // saving a lens[] load on every probe. Length is still verified below
    // before counting, so a crafted hash hit can never false-match: if the
    // stored word is shorter, the byte loop hits its trailing separator
    // (or EOF) against a word byte and fails; if it is longer with an equal
    // prefix, the lens check rejects it and probing continues.
    if (hashes[id] === h) {
      const s2 = starts[id];
      let eq = true;
      for (let k = 0; k < len; k++) {
        if (buf[s2 + k] !== buf[st + k]) { eq = false; break; }
      }
      if (eq && lens[id] === len) {
        counts[id]++;
        break;
      }
    }
    idx = (idx + 1) & mask;
  }
}

// Byte-wise lexicographic comparison of two entries (prefix sorts first).
function lexCmp(a, b) {
  const la = lens[a];
  const lb = lens[b];
  const sa = starts[a];
  const sb = starts[b];
  const m = la < lb ? la : lb;
  for (let k = 0; k < m; k++) {
    const d = buf[sa + k] - buf[sb + k];
    if (d !== 0) return d;
  }
  return la - lb;
}

const rankCmp = (a, b) => counts[b] - counts[a] || lexCmp(a, b);

let top;
if (size <= 4096) {
  const ids = [];
  for (let id = 0; id < size; id++) ids.push(id);
  ids.sort(rankCmp);
  top = ids.slice(0, 10);
} else {
  // Threshold = 10th largest count (typed-array numeric sort is fast).
  const cs = counts.slice(0, size);
  cs.sort();
  const thresh = cs[size - 10];
  const greater = [];
  const equal = [];
  for (let id = 0; id < size; id++) {
    if (counts[id] > thresh) greater.push(id);
    else if (counts[id] === thresh) equal.push(id);
  }
  // From the tied group only the lexicographically smallest few are needed;
  // a bounded max-heap finds them without sorting the whole group.
  const need = 10 - greater.length;
  let chosen;
  if (equal.length <= need) {
    chosen = equal;
  } else {
    const heap = equal.slice(0, need);
    const siftDown = (p) => {
      for (;;) {
        const l = p * 2 + 1;
        const r = l + 1;
        let big = p;
        if (l < heap.length && lexCmp(heap[l], heap[big]) > 0) big = l;
        if (r < heap.length && lexCmp(heap[r], heap[big]) > 0) big = r;
        if (big === p) break;
        const t = heap[p];
        heap[p] = heap[big];
        heap[big] = t;
        p = big;
      }
    };
    for (let p = (need >> 1) - 1; p >= 0; p--) siftDown(p);
    for (let j = need; j < equal.length; j++) {
      if (lexCmp(equal[j], heap[0]) < 0) {
        heap[0] = equal[j];
        siftDown(0);
      }
    }
    chosen = heap;
  }
  top = greater.concat(chosen).sort(rankCmp);
}

let out = '';
for (const id of top) {
  out += buf.toString('latin1', starts[id], starts[id] + lens[id]) + ' ' + counts[id] + '\n';
}

const outPath = '/output/' + inName.slice(0, -3) + '.out';
try {
  fs.writeFileSync(outPath, out);
} catch (err) {
  // Grading provides /output; create it only if it is somehow missing, so
  // the normal path pays no extra syscall.
  if (err && err.code === 'ENOENT') {
    fs.mkdirSync('/output', { recursive: true });
    fs.writeFileSync(outPath, out);
  } else {
    throw err;
  }
}
