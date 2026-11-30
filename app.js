/* Datenfluss-Werkstatt – Anwendungslogik */
(function () {
  'use strict';
  const FN = window.FN, CF = 'Eigene Funktionen';
  const $ = (id) => document.getElementById(id);
  const uid = () => Math.random().toString(36).slice(2, 9);
  const esc = (s) => String(s ?? '').replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
  const fail = (c) => { throw new Error(c); };
  const fresh = () => ({
    name: 'Mein Datenfluss', cells: {}, active: 'main', view: { x: 60, y: 60, z: 1 },
    tabs: [{ id: 'main', name: 'Hauptdiagramm', nodes: [], edges: [] }],
  });
  const LS = 'dfw.state';
  const NAMES = { input: 'Eingabe', output: 'Ausgabe', split: 'Verteiler', cell: 'Zellbezug', range: 'Bereich' };
  const DESC = {
    input: 'Ein Wert (Zahl, Text, WAHR/FALSCH). In Funktionen wird er zum Parameter.',
    output: 'Zeigt das Ergebnis. In Funktionen ist sie der Rückgabewert.',
    split: 'Gibt einen Wert an mehrere Bausteine weiter.',
    cell: 'Liest eine Zelle der Tabelle, z. B. A1.',
    range: 'Liest einen Zellbereich, z. B. A1:B5.',
  };
  const COLS = 10, ROWS = 50, NW = 176;
  let S = fresh(), sel = null, LAST = {}, CC = {}, depth = 0, drag = null, dragSpec = null;
  let undo = [], redo = [], typing = false, saveT = 0, SC = 'A1', fnSig = '';
  const hidden = new Set();
  const cur = () => S.tabs.find((t) => t.id === S.active) || S.tabs[0];
  const byId = (t, id) => t.nodes.find((n) => n.id === id);
  const say = (m) => { $('msg').textContent = m; clearTimeout(say.t); say.t = setTimeout(() => ($('msg').textContent = ''), 4000); };

  /* ---------- Werte & Zellen ---------- */
  const out = (v) => (typeof v === 'number' && !isFinite(v) ? fail('#ZAHL!') : v);
  const parseLit = (s) => {
    s = String(s ?? '').trim();
    if (s === '') return '';
    if (/^-?\d+([.,]\d+)?([eE][-+]?\d+)?$/.test(s)) return Number(s.replace(',', '.'));
    const u = s.toUpperCase();
    if (u === 'WAHR') return true;
    if (u === 'FALSCH') return false;
    return s.length > 1 && s[0] === '"' && s.endsWith('"') ? s.slice(1, -1) : s;
  };
  const colN = (s) => [...s].reduce((n, c) => n * 26 + c.charCodeAt(0) - 64, 0);
  const colL = (n) => { let s = ''; for (; n > 0; n = Math.floor((n - 1) / 26)) s = String.fromCharCode(65 + ((n - 1) % 26)) + s; return s; };
  const refOf = (a) => { const m = /^\$?([A-Z]+)\$?(\d+)$/.exec(String(a).toUpperCase()); return m ? [colN(m[1]), +m[2]] : fail('#BEZUG!'); };
  const cellVal = (a) => {
    a = String(a).toUpperCase().replace(/\$/g, '');
    refOf(a);
    const c = CC[a];
    if (c) return c.b ? fail('#ZIRKEL!') : c.e ? fail(c.e) : c.v;
    const o = (CC[a] = { b: 1 }), raw = S.cells[a] ?? '';
    try { o.v = raw[0] === '=' ? evalAst(parse(raw.slice(1)), ENV) : parseLit(raw); }
    catch (e) { o.e = e.message; throw e; }
    finally { o.b = 0; }
    return o.v;
  };
  const rangeVal = (s) => {
    const [p, q] = s.split(':'), a = refOf(p), b = refOf(q || p), r = [];
    for (let y = Math.min(a[1], b[1]); y <= Math.max(a[1], b[1]); y++) {
      const row = [];
      for (let x = Math.min(a[0], b[0]); x <= Math.max(a[0], b[0]); x++) row.push(cellVal(colL(x) + y));
      r.push(row);
    }
    return r;
  };
  const ENV = { cell: cellVal, rng: rangeVal, name: () => fail('#NAME?') };
  const tp = (v) => (Array.isArray(v) ? 'rng' : typeof v === 'number' ? 'num' : typeof v === 'boolean' ? 'bool' : 'txt');
  const fmt = (v) => (typeof v === 'number' ? String(+v.toPrecision(12)).replace('.', ',')
    : typeof v === 'boolean' ? (v ? 'WAHR' : 'FALSCH')
    : Array.isArray(v) ? `[${v.length}×${v[0].length}]` : v ?? '');

  /* ---------- Formel-Parser (Calc-Syntax: ; trennt, , ist Dezimalzeichen) ---------- */
  function parse(src) {
    const s = src.trim(), T = [];
    const re = /\s*(?:(\d+(?:[.,]\d+)?(?:[eE][-+]?\d+)?)|"((?:[^"]|"")*)"|(\$?[A-Za-z]+\$?\d+(?::\$?[A-Za-z]+\$?\d+)?)(?![\wÄÖÜäöüß.(])|([A-Za-zÄÖÜäöüß_][\wÄÖÜäöüß.]*)|(<>|<=|>=|[-+*/^&=<>();]))/gy;
    for (let pos = 0; pos < s.length;) {
      re.lastIndex = pos;
      const m = re.exec(s);
      if (!m) fail('#SYNTAX!');
      pos = re.lastIndex;
      if (m[1]) T.push({ k: 'n', v: m[1] });
      else if (m[2] !== undefined) T.push({ k: 's', v: m[2].replace(/""/g, '"') });
      else if (m[3]) T.push({ k: 'c', v: m[3].toUpperCase().replace(/\$/g, '') });
      else if (m[4]) T.push({ k: 'w', v: m[4] });
      else T.push({ k: 'o', v: m[5] });
    }
    let i = 0;
    const is = (...o) => T[i] && T[i].k === 'o' && o.includes(T[i].v);
    const bin = (next, ...ops) => () => {
      let l = next();
      while (is(...ops)) { const op = T[i++].v; l = { t: 'op', op, l, r: next() }; }
      return l;
    };
    const primary = () => {
      const t = T[i++];
      if (!t) fail('#SYNTAX!');
      if (t.k === 'n') return { t: 'n', v: t.v };
      if (t.k === 's') return { t: 's', v: t.v };
      if (t.k === 'c') return { t: t.v.includes(':') ? 'r' : 'c', v: t.v };
      if (t.k === 'o' && t.v === '(') { const e = cmpE(); if (!is(')')) fail('#SYNTAX!'); i++; return e; }
      if (t.k !== 'w') fail('#SYNTAX!');
      const u = t.v.toUpperCase();
      if (!is('(')) return u === 'WAHR' || u === 'FALSCH' ? { t: 'b', v: u === 'WAHR' } : { t: 'w', v: t.v };
      i++;
      const a = [];
      if (!is(')')) { do { if (is(';')) i++; a.push(cmpE()); } while (is(';')); }
      if (!is(')')) fail('#SYNTAX!');
      i++;
      return { t: 'call', n: u, a };
    };
    const unary = () => (is('-') ? (i++, { t: 'neg', x: unary() }) : is('+') ? (i++, unary()) : primary());
    const pow = bin(unary, '^'), mul = bin(pow, '*', '/'), add = bin(mul, '+', '-'), cat = bin(add, '&');
    const cmpE = bin(cat, '=', '<>', '<', '>', '<=', '>=');
    const r = cmpE();
    return i < T.length ? fail('#SYNTAX!') : r;
  }
  function evalAst(a, E) {
    switch (a.t) {
      case 'n': return Number(a.v.replace(',', '.'));
      case 's': case 'b': return a.v;
      case 'c': return E.cell(a.v);
      case 'r': return E.rng(a.v);
      case 'w': return E.name(a.v);
      case 'neg': return FN.neg.fn(evalAst(a.x, E));
      case 'op': return out(FN[a.op].fn(evalAst(a.l, E), evalAst(a.r, E)));
      default: {
        const f = FN[a.n];
        if (!f) fail('#NAME?');
        if (a.a.length < f.min) fail('#NV!');
        return out(f.fn(...a.a.map((x) => (f.lazy ? () => evalAst(x, E) : evalAst(x, E)))));
      }
    }
  }

  /* ---------- Diagramm-Auswertung ---------- */
  const inOrder = (t) => t.nodes.filter((n) => n.type === 'input').sort((a, b) => a.y - b.y || a.x - b.x).map((n) => n.id);
  const hiPort = (t, n) => t.edges.reduce((m, e) => (e.to === n.id ? Math.max(m, e.port + 1) : m), 0);
  function portN(t, n) {
    if (['input', 'cell', 'range'].includes(n.type)) return 0;
    if (n.type !== 'fn') return 1;
    const f = FN[n.fn];
    if (!f) return Math.max(1, hiPort(t, n));
    return f.min === f.max ? f.min : Math.min(f.max, Math.max(f.min, hiPort(t, n) + 1));
  }
  function ev(cx, n) {
    const r = cx.m[n.id];
    if (r) return r.e ? fail(r.e) : r.v;
    if (cx.busy.has(n.id)) fail('#ZIRKEL!');
    cx.busy.add(n.id);
    try { const v = calc(cx, n); cx.m[n.id] = { v }; return v; }
    catch (e) { cx.m[n.id] = { e: e.message }; throw e; }
    finally { cx.busy.delete(n.id); }
  }
  function calc(cx, n) {
    const t = cx.tab;
    const src = (i) => { const e = t.edges.find((x) => x.to === n.id && x.port === i); return e && byId(t, e.from); };
    switch (n.type) {
      case 'input': return cx.args ? cx.args[cx.order.indexOf(n.id)] : parseLit(n.val);
      case 'output': case 'split': { const s = src(0); return s ? ev(cx, s) : fail('#NV!'); }
      case 'cell': return cellVal(n.ref || 'A1');
      case 'range': return String(n.ref).includes(':') ? rangeVal(n.ref) : cellVal(n.ref);
    }
    const f = FN[n.fn];
    if (!f) fail('#NAME?');
    const hi = hiPort(t, n), a = [];
    if (hi < f.min) fail('#NV!');
    for (let i = 0; i < hi; i++) {
      const s = src(i);
      a.push(f.lazy ? (s ? () => ev(cx, s) : undefined) : s ? ev(cx, s) : '');
    }
    return out(f.fn(...a));
  }
  function runFn(t, args) {
    if (depth > 100) fail('#STAPEL!');
    depth++;
    try {
      const o = t.nodes.find((n) => n.type === 'output');
      return o ? ev({ tab: t, args, order: inOrder(t), m: {}, busy: new Set() }, o) : fail('#BEZUG!');
    } finally { depth--; }
  }
  function syncFns() {
    Object.keys(FN).forEach((k) => FN[k].cat === CF && delete FN[k]);
    S.tabs.filter((t) => t.id !== 'main').forEach((t) => {
      const ps = inOrder(t).map((id, i) => byId(t, id).label || 'Wert' + (i + 1));
      FN[t.name] = { cat: CF, name: t.name, min: ps.length, max: ps.length, params: ps, label: `${t.name}(${ps.join('; ')})`, fn: (...a) => runFn(t, a) };
    });
  }

  /* ---------- Term <-> Diagramm ---------- */
  const OPS = ['+', '-', '*', '/', '^', '&', '=', '<>', '<', '>', '<=', '>='];
  const lit = (v) => (typeof v === 'string' ? `"${v}"` : fmt(v));
  function termOf(t, n, seen = new Set()) {
    if (seen.has(n.id)) return '…';
    seen = new Set(seen).add(n.id);
    const arg = (i) => { const e = t.edges.find((x) => x.to === n.id && x.port === i); return e ? termOf(t, byId(t, e.from), seen) : ''; };
    switch (n.type) {
      case 'input': return n.label || lit(parseLit(n.val));
      case 'cell': case 'range': return n.ref;
      case 'output': case 'split': return arg(0);
      default: {
        const a = Array.from({ length: hiPort(t, n) }, (_, i) => arg(i));
        if (n.fn === 'neg') return '-' + a[0];
        return OPS.includes(n.fn) ? `(${a[0]}${n.fn}${a[1]})` : `${n.fn}(${a.join(';')})`;
      }
    }
  }
  const strip = (s) => (s[0] === '(' && s.endsWith(')') && !s.slice(1, -1).includes('(') ? s.slice(1, -1) : s);
  const hgt = (t, n) => 40 + 24 * (portN(t, n) + (n.type === 'input' ? 1 : n.type === 'cell' || n.type === 'range' ? 2 : 1));
  function tidy(t) {
    const L = {};
    const lay = (n, s = new Set()) => {
      if (L[n.id] != null) return L[n.id];
      if (s.has(n.id)) return 0;
      s.add(n.id);
      const ins = t.edges.filter((e) => e.to === n.id && byId(t, e.from));
      return (L[n.id] = ins.length ? 1 + Math.max(...ins.map((e) => lay(byId(t, e.from), s))) : 0);
    };
    const y = {};
    t.nodes.forEach((n) => lay(n));
    t.nodes.forEach((n) => {
      const l = L[n.id];
      y[l] = y[l] ?? 40;
      n.x = 40 + l * 250; n.y = y[l]; y[l] += hgt(t, n) + 24;
    });
  }
  function build(t, term) {
    const ast = parse(term[0] === '=' ? term.slice(1) : term);
    const mk = (type, x) => { const n = { id: uid(), type, x: 0, y: 0, ...x }; t.nodes.push(n); return n; };
    const link = (a, b, port) => t.edges.push({ id: uid(), from: a.id, to: b.id, port });
    const walk = (a) => {
      switch (a.t) {
        case 'n': return mk('input', { val: a.v });
        case 's': return mk('input', { val: `"${a.v}"` });
        case 'b': return mk('input', { val: a.v ? 'WAHR' : 'FALSCH' });
        case 'c': return mk('cell', { ref: a.v });
        case 'r': return mk('range', { ref: a.v });
        case 'w': return t.nodes.find((n) => n.type === 'input' && n.label === a.v) || mk('input', { label: a.v, val: '0' });
        case 'neg': { const n = mk('fn', { fn: 'neg' }); link(walk(a.x), n, 0); return n; }
        case 'op': { const n = mk('fn', { fn: a.op }); link(walk(a.l), n, 0); link(walk(a.r), n, 1); return n; }
        default: {
          const f = FN[a.n];
          if (!f) fail('#NAME? ' + a.n);
          const n = mk('fn', { fn: a.n });
          a.a.forEach((x, i) => link(walk(x), n, i));
          return n;
        }
      }
    };
    const o = mk('output');
    link(walk(ast), o, 0);
    tidy(t);
  }

  /* ---------- Verlauf, Speichern ---------- */
  const snap = () => JSON.stringify({ name: S.name, tabs: S.tabs, cells: S.cells });
  const push = () => { undo.push(snap()); if (undo.length > 100) undo.shift(); redo = []; };
  function restore(js) {
    const o = JSON.parse(js);
    S.name = o.name; S.tabs = o.tabs; S.cells = o.cells;
    if (!S.tabs.some((t) => t.id === S.active)) S.active = 'main';
    sel = null; draw();
  }
  const doUndo = () => { if (undo.length) { redo.push(snap()); restore(undo.pop()); } };
  const doRedo = () => { if (redo.length) { undo.push(snap()); restore(redo.pop()); } };
  const save = () => { try { localStorage.setItem(LS, JSON.stringify(S)); } catch (e) { say('Autosave nicht möglich'); } };
  const later = () => { clearTimeout(saveT); saveT = setTimeout(save, 300); };
  function load(o) {
    if (!o || !Array.isArray(o.tabs) || !o.tabs.length) fail('Keine gültige Datenfluss-Datei');
    S = { ...fresh(), ...o };
    S.tabs.forEach((t) => { t.nodes = t.nodes || []; t.edges = t.edges || []; });
    if (!S.tabs.some((t) => t.id === 'main')) S.tabs[0].id = 'main';
    if (!S.tabs.some((t) => t.id === S.active)) S.active = 'main';
    undo = []; redo = []; sel = null; SC = 'A1';
  }

  /* ---------- Darstellung ---------- */
  const VP = $('viewport'), W = $('world'), EG = $('edges');
  const applyView = () => {
    const v = S.view;
    W.style.transform = `translate(${v.x}px,${v.y}px) scale(${v.z})`;
    $('zLbl').textContent = Math.round(v.z * 100) + ' %';
    later();
  };
  const toWorld = (cx, cy) => { const r = VP.getBoundingClientRect(), v = S.view; return [(cx - r.left - v.x) / v.z, (cy - r.top - v.y) / v.z]; };
  const zoomAt = (f, cx, cy) => {
    const v = S.view, r = VP.getBoundingClientRect(), z = Math.min(2.5, Math.max(0.2, v.z * f)), k = z / v.z;
    cx -= r.left; cy -= r.top;
    v.x = cx - (cx - v.x) * k; v.y = cy - (cy - v.y) * k; v.z = z;
    applyView();
  };
  function fit() {
    const t = cur(), R = VP.getBoundingClientRect();
    if (!t.nodes.length) { S.view = { x: 60, y: 60, z: 1 }; return applyView(); }
    const x0 = Math.min(...t.nodes.map((n) => n.x)), y0 = Math.min(...t.nodes.map((n) => n.y));
    const x1 = Math.max(...t.nodes.map((n) => n.x)) + NW, y1 = Math.max(...t.nodes.map((n) => n.y + hgt(t, n)));
    const z = Math.min(1.2, Math.max(0.2, Math.min((R.width - 80) / (x1 - x0), (R.height - 80) / (y1 - y0))));
    S.view = { z, x: (R.width - (x1 - x0) * z) / 2 - x0 * z, y: (R.height - (y1 - y0) * z) / 2 - y0 * z };
    applyView();
  }
  function palette() {
    const q = $('search').value.toLowerCase(), G = new Map([['Ein- und Ausgabe', [
      ['input', '123', 'Eingabe (Wert)'], ['output', '▶', 'Ausgabe'], ['split', '●', 'Verteiler'], ['cell', 'A1', 'Zellbezug'], ['range', 'A:A', 'Bereich',
      ]].map(([t, i, l]) => ({ d: `data-t="${t}"`, i, l, k: 'k-' + t }))]]);
    Object.values(FN).forEach((f) => {
      if (!G.has(f.cat)) G.set(f.cat, []);
      G.get(f.cat).push({ d: `data-fn="${esc(f.name)}"`, i: f.name.length < 3 ? f.name : 'ƒ', l: f.label, k: f.cat === CF ? 'k-cf' : 'k-fn' });
    });
    let h = '';
    G.forEach((a, g) => {
      a = a.filter((x) => x.l.toLowerCase().includes(q));
      if (!a.length) return;
      h += `<div class="grp" data-g="${esc(g)}">${hidden.has(g) && !q ? '▶' : '▼'} ${esc(g)}</div>`;
      if (q || !hidden.has(g)) h += a.map((x) => `<div class="pitem" draggable="true" ${x.d}><span class="ico ${x.k}">${esc(x.i)}</span>${esc(x.l)}</div>`).join('');
    });
    $('palette').innerHTML = h;
  }
  function tabs() {
    $('tabs').innerHTML = S.tabs.map((t) => `<button class="tab${t.id === S.active ? ' on' : ''}" data-id="${t.id}">${esc(t.id === 'main' ? t.name : 'ƒ ' + t.name)}${t.id === 'main' ? '' : '<span class="x" data-x="1">×</span>'}</button>`).join('')
      + '<button class="tab add" id="tAdd">+ Funktion</button>';
  }
  function nodeHtml(t, n) {
    const f = n.type === 'fn' ? FN[n.fn] : null, np = portN(t, n);
    const kind = n.type === 'fn' ? (f && f.cat === CF ? 'cf' : 'fn') : n.type;
    const ttl = n.type === 'fn' ? n.fn : n.type === 'input' && n.label ? n.label : NAMES[n.type];
    const ico = n.type === 'fn' ? (n.fn.length < 3 ? n.fn : 'ƒ') : { input: '123', output: '▶', split: '●', cell: 'A1', range: 'A:A' }[n.type];
    let rows = '', ports = '';
    if (n.type === 'input') rows = `<div class="row"><input class="nin" data-f="val" value="${esc(n.val)}" aria-label="Wert"></div>`;
    else if (n.type === 'cell' || n.type === 'range') rows = `<div class="row"><input class="nin" data-f="ref" value="${esc(n.ref)}" aria-label="Bezug"></div><div class="row nval"></div>`;
    else {
      for (let i = 0; i < np; i++) {
        const lb = n.type === 'fn' ? (f && f.params ? f.params[i] : n.fn === 'WENN' ? ['Bedingung', 'dann', 'sonst'][i] : 'abcdefgh'[i]) : n.type === 'output' ? 'Ergebnis' : 'Wert';
        rows += `<div class="row plabel">${esc(lb)}</div>`;
        ports += `<i class="port in" data-i="${i}" style="top:${40 + 24 * i}px"></i>`;
      }
      rows += '<div class="row nval"></div>';
    }
    if (n.type !== 'output') ports += '<i class="port out" style="top:40px"></i>';
    return `<div class="node" data-id="${n.id}" style="left:${n.x}px;top:${n.y}px"><div class="nhead"><span class="ico k-${kind}">${esc(ico)}</span><span class="ttl">${esc(ttl)}</span></div>${rows}${ports}</div>`;
  }
  function drawEdges(tmp) {
    const t = cur();
    let h = '';
    t.edges.forEach((e) => {
      const a = byId(t, e.from), b = byId(t, e.to);
      if (!a || !b || e.port >= portN(t, b)) return;
      const x1 = a.x + NW, y1 = a.y + 48, x2 = b.x, y2 = b.y + 48 + 24 * e.port, d = Math.max(40, Math.abs(x2 - x1) / 2);
      const r = LAST[a.id], c = r ? (r.e ? 'err' : tp(r.v)) : '';
      const p = `M${x1} ${y1}C${x1 + d} ${y1},${x2 - d} ${y2},${x2} ${y2}`;
      h += `<path class="edge ${c}${sel && sel.id === e.id ? ' sel' : ''}" d="${p}"/><path class="hit" data-e="${e.id}" d="${p}"/>`;
    });
    EG.innerHTML = h + (tmp || '');
  }
  function refresh() {
    CC = {};
    const t = cur(), cx = { tab: t, args: null, order: inOrder(t), m: {}, busy: new Set() };
    t.nodes.forEach((n) => { try { ev(cx, n); } catch (e) { /* Fehler stehen in cx.m */ } });
    LAST = cx.m;
    W.querySelectorAll('.node').forEach((el) => {
      const r = LAST[el.dataset.id], c = !r ? '' : r.e ? 'err' : tp(r.v);
      el.classList.remove('num', 'txt', 'bool', 'rng', 'err');
      if (c) { el.classList.add(c); el.dataset.t = c; } else delete el.dataset.t;
      const v = el.querySelector('.nval');
      if (v) v.textContent = r ? (r.e ? r.e : fmt(r.v)) : '';
    });
    drawEdges();
    $('grid').querySelectorAll('td[data-a]').forEach((td) => {
      const a = td.dataset.a, raw = S.cells[a] ?? '';
      td.className = a === SC ? 'cur' : '';
      if (raw === '') { td.textContent = ''; return; }
      try { const v = cellVal(a); td.textContent = fmt(v); if (typeof v === 'number') td.className += ' n'; }
      catch (e) { td.textContent = e.message; td.className += ' e'; }
    });
    later();
  }
  function inspect() {
    const t = cur(), n = sel && sel.k === 'n' && byId(t, sel.id);
    let h = '';
    if (n) {
      const f = FN[n.fn];
      h = `<h2>${esc(n.type === 'fn' ? n.fn : NAMES[n.type])}</h2><p>${esc(n.type === 'fn' ? (f ? f.label : 'Unbekannte Funktion') : DESC[n.type])}</p>`;
      if (n.type === 'input') h += `<h3>Name (Parameter)</h3><input data-a="label" value="${esc(n.label || '')}" placeholder="z. B. netto">`;
      if (f && f.cat === CF) h += '<button data-a="open">Funktion bearbeiten</button>';
      h += `<h3>Term</h3><code>${esc(termOf(t, n) || '–')}</code><button data-a="del">Baustein löschen</button>`;
    } else {
      const outs = t.nodes.filter((o) => o.type === 'output');
      h = `<h2>${esc(t.name)}</h2><p>Wähle einen Baustein aus, um ihn zu bearbeiten. So entsteht ein Datenfluss:<br>① Eingaben oder Zellbezüge einfügen<br>② Funktionen dazwischen setzen<br>③ alles mit einer Ausgabe verbinden</p>`;
      if (t.id === 'main') h += '<h3>Als Funktion speichern</h3><input id="fnName" placeholder="Name, z. B. BRUTTO"><button data-a="mkfn">Diagramm → Funktion</button><p>Benannte Eingaben werden zu Parametern, die Ausgabe zum Rückgabewert.</p>';
      else h += `<h3>Funktionsname</h3><input data-a="fname" value="${esc(t.name)}"><p>Parameter: ${esc((FN[t.name] ? FN[t.name].params : []).join('; ') || 'keine')}. Die Eingaben stehen von oben nach unten für Argument 1, 2, …</p>`;
      h += '<h3>Termdarstellung</h3>' + (outs.length ? outs.map((o) => `<code>=${esc(strip(termOf(t, o)))}</code>`).join('') : '<p>Füge eine Ausgabe hinzu, um den Term zu sehen.</p>');
      h += '<h3>Term → Datenflussdiagramm</h3><textarea id="tIn" rows="2" placeholder=\'z. B. =WENN(A1>=50;"ja";"nein")\'></textarea><button class="primary" data-a="conv">In Diagramm umwandeln</button><p>Trenne Argumente mit ; und Dezimalstellen mit ,. Unbekannte Namen werden zu benannten Eingaben.</p>';
    }
    $('insp').innerHTML = h;
  }
  function draw() {
    syncFns();
    const sig = Object.values(FN).filter((f) => f.cat === CF).map((f) => f.label).join('|');
    if (sig !== fnSig) { fnSig = sig; palette(); }
    const t = cur();
    $('name').value = S.name;
    tabs();
    W.querySelectorAll('.node').forEach((e) => e.remove());
    W.insertAdjacentHTML('beforeend', t.nodes.map((n) => nodeHtml(t, n)).join(''));
    $('empty').hidden = t.nodes.length > 0;
    selUI(); refresh(); applyView();
  }
  function selUI() {
    W.querySelectorAll('.node').forEach((e) => e.classList.toggle('sel', !!sel && sel.k === 'n' && sel.id === e.dataset.id));
    drawEdges(); inspect();
  }
  const select = (s) => { sel = s; selUI(); };

  /* ---------- Aktionen ---------- */
  function addNode(sp, x, y) {
    push();
    const n = { id: uid(), type: sp.t || 'fn', x: Math.round(x), y: Math.round(y) };
    if (sp.fn) n.fn = sp.fn;
    if (n.type === 'input') n.val = '0';
    if (n.type === 'cell') n.ref = SC;
    if (n.type === 'range') n.ref = 'A1:A3';
    cur().nodes.push(n);
    sel = { k: 'n', id: n.id };
    draw();
  }
  function del() {
    if (!sel) return;
    const t = cur();
    push();
    if (sel.k === 'n') { t.nodes = t.nodes.filter((n) => n.id !== sel.id); t.edges = t.edges.filter((e) => e.from !== sel.id && e.to !== sel.id); }
    else t.edges = t.edges.filter((e) => e.id !== sel.id);
    sel = null; draw();
  }
  function validName(raw) {
    const n = raw.trim().toUpperCase().replace(/\s+/g, '_');
    if (!/^[A-ZÄÖÜ_][A-ZÄÖÜ0-9_.]*$/.test(n) || /^[A-Z]+\d+$/.test(n)) return say('Ungültiger Funktionsname'), null;
    if (FN[n] && FN[n].cat !== CF) return say('Name ist bereits eine Standardfunktion'), null;
    if (S.tabs.some((t) => t.name === n)) return say('Name ist schon vergeben'), null;
    return n;
  }
  function newFn(name, src) {
    push();
    const t = { id: uid(), name, nodes: src ? JSON.parse(JSON.stringify(src.nodes)) : [], edges: src ? JSON.parse(JSON.stringify(src.edges)) : [] };
    S.tabs.push(t); S.active = t.id; sel = null;
    draw(); fit();
    say(src ? `Funktion ${name} gespeichert` : 'Setze Eingaben und eine Ausgabe, dann ist die Funktion einsatzbereit');
  }
  const EX = [
    { n: 'Bestanden-Prüfung', t: '=WENN(punkte>=50;"bestanden";"durchgefallen")' },
    { n: 'Preis mit MwSt.', t: '=RUNDEN(netto*(1+satz/100);2)' },
    { n: 'Summe aus Tabelle', c: { A1: '12', A2: '30', A3: '7', B1: '=MITTELWERT(A1:A3)' }, t: '=SUMME(A1:A3)*2' },
    { n: 'Eigene Funktion: Fakultät', f: ['FAK', '=WENN(n<=1;1;n*FAK(n-1))'], t: '=FAK(5)' },
  ];
  function example(i) {
    const e = EX[i];
    S = fresh(); S.name = e.n; S.cells = e.c || {};
    try {
      if (e.f) { const t = { id: uid(), name: e.f[0], nodes: [], edges: [] }; S.tabs.push(t); FN[t.name] = { cat: CF, name: t.name, min: 1, max: 1 }; build(t, e.f[1]); }
      syncFns(); build(S.tabs[0], e.t);
    } catch (x) { say(x.message); }
    undo = []; redo = []; sel = null; SC = 'A1'; draw(); fit();
  }
  function convert(term) {
    const t = cur();
    try {
      push(); const sn = snap();
      const tmp = { nodes: [], edges: [] };
      build(tmp, term);
      const dy = t.nodes.length ? Math.max(...t.nodes.map((n) => n.y + hgt(t, n))) + 40 : 0;
      tmp.nodes.forEach((n) => { n.y += dy; });
      t.nodes.push(...tmp.nodes); t.edges.push(...tmp.edges);
      draw(); fit();
    } catch (e) { undo.pop(); say('Term nicht umwandelbar: ' + e.message); }
  }

  /* ---------- Ereignisse ---------- */
  $('palette').addEventListener('click', (e) => {
    const g = e.target.closest('.grp'), it = e.target.closest('.pitem');
    if (g) { hidden.has(g.dataset.g) ? hidden.delete(g.dataset.g) : hidden.add(g.dataset.g); palette(); }
    if (it) {
      const R = VP.getBoundingClientRect(), k = cur().nodes.length % 6 * 20;
      const [x, y] = toWorld(R.left + R.width / 2 - 88 + k, R.top + R.height / 2 - 40 + k);
      addNode({ t: it.dataset.t, fn: it.dataset.fn }, x, y);
    }
  });
  $('palette').addEventListener('dragstart', (e) => { const it = e.target.closest('.pitem'); dragSpec = it && { t: it.dataset.t, fn: it.dataset.fn }; });
  VP.addEventListener('dragover', (e) => e.preventDefault());
  VP.addEventListener('drop', (e) => { e.preventDefault(); if (dragSpec) { const [x, y] = toWorld(e.clientX, e.clientY); addNode(dragSpec, x - 88, y - 17); dragSpec = null; } });
  $('search').addEventListener('input', palette);

  VP.addEventListener('pointerdown', (e) => {
    const t = e.target;
    if (e.button || t.closest('.runbar,.legend,.zoom')) return;
    const node = t.closest('.node'), id = node && node.dataset.id, cn = cur();
    if (t.closest('.hit')) return select({ k: 'e', id: t.closest('.hit').dataset.e });
    if (t.matches('input')) return select({ k: 'n', id });
    if (t.closest('.port.out')) { drag = { k: 'wire', id }; return; }
    if (node) {
      select({ k: 'n', id });
      if (t.closest('.nhead')) { const n = byId(cn, id); drag = { k: 'node', n, el: node, sx: e.clientX, sy: e.clientY, ox: n.x, oy: n.y, moved: false }; }
      return;
    }
    select(null);
    drag = { k: 'pan', sx: e.clientX, sy: e.clientY, vx: S.view.x, vy: S.view.y };
  });
  window.addEventListener('pointermove', (e) => {
    if (!drag) return;
    const v = S.view;
    if (drag.k === 'pan') { v.x = drag.vx + e.clientX - drag.sx; v.y = drag.vy + e.clientY - drag.sy; applyView(); }
    else if (drag.k === 'node') {
      if (!drag.moved) { push(); drag.moved = true; }
      drag.n.x = Math.round(drag.ox + (e.clientX - drag.sx) / v.z); drag.n.y = Math.round(drag.oy + (e.clientY - drag.sy) / v.z);
      drag.el.style.left = drag.n.x + 'px'; drag.el.style.top = drag.n.y + 'px';
      drawEdges();
    } else {
      const a = byId(cur(), drag.id), [x, y] = toWorld(e.clientX, e.clientY), x1 = a.x + NW, y1 = a.y + 48, d = Math.max(40, Math.abs(x - x1) / 2);
      drawEdges(`<path class="edge tmp" d="M${x1} ${y1}C${x1 + d} ${y1},${x - d} ${y},${x} ${y}"/>`);
    }
  });
  window.addEventListener('pointerup', (e) => {
    if (!drag) return;
    const d = drag; drag = null;
    if (d.k === 'wire') {
      const p = document.elementFromPoint(e.clientX, e.clientY), port = p && p.closest('.port.in'), nd = port && port.closest('.node');
      if (nd && nd.dataset.id !== d.id) {
        const t = cur(), i = +port.dataset.i;
        push();
        t.edges = t.edges.filter((x) => !(x.to === nd.dataset.id && x.port === i));
        t.edges.push({ id: uid(), from: d.id, to: nd.dataset.id, port: i });
        draw();
      } else drawEdges();
    } else if (d.k === 'node') refresh();
  });
  VP.addEventListener('wheel', (e) => { e.preventDefault(); zoomAt(Math.exp(-e.deltaY * (e.ctrlKey ? 0.01 : 0.0015)), e.clientX, e.clientY); }, { passive: false });
  W.addEventListener('input', (e) => {
    const f = e.target.dataset.f, n = f && byId(cur(), e.target.closest('.node').dataset.id);
    if (!n) return;
    if (!typing) { push(); typing = true; }
    n[f] = e.target.value;
    if (f === 'ref') n.ref = n.ref.toUpperCase();
    refresh();
  });
  W.addEventListener('change', () => { typing = false; draw(); });
  document.addEventListener('keydown', (e) => {
    const k = e.key.toLowerCase(), typingNow = /^(INPUT|TEXTAREA|SELECT)$/.test(document.activeElement.tagName);
    if ((e.ctrlKey || e.metaKey) && k === 'z' && !typingNow) { e.preventDefault(); e.shiftKey ? doRedo() : doUndo(); }
    else if ((e.ctrlKey || e.metaKey) && k === 'y' && !typingNow) { e.preventDefault(); doRedo(); }
    else if ((k === 'delete' || k === 'backspace') && !typingNow) { e.preventDefault(); del(); }
  });

  $('tabs').addEventListener('click', (e) => {
    if (e.target.id === 'tAdd') { const n = validName(prompt('Name der neuen Funktion (z. B. BRUTTO):') || ''); return n && newFn(n); }
    const b = e.target.closest('.tab');
    if (!b) return;
    if (e.target.dataset.x) {
      if (!confirm('Diese Funktion löschen?')) return;
      push(); S.tabs = S.tabs.filter((t) => t.id !== b.dataset.id); S.active = 'main';
    } else S.active = b.dataset.id;
    sel = null; draw(); fit();
  });
  $('insp').addEventListener('click', (e) => {
    const a = e.target.dataset.a, t = cur();
    if (a === 'del') del();
    else if (a === 'open') { const x = S.tabs.find((q) => q.name === byId(t, sel.id).fn); if (x) { S.active = x.id; sel = null; draw(); fit(); } }
    else if (a === 'conv') convert($('tIn').value);
    else if (a === 'mkfn') { const n = validName($('fnName').value); if (n) newFn(n, t); }
  });
  $('insp').addEventListener('change', (e) => {
    const a = e.target.dataset.a, t = cur();
    if (a === 'label') { push(); byId(t, sel.id).label = e.target.value.trim(); draw(); }
    if (a === 'fname') {
      const old = t.name; t.name = old; const n = validName(e.target.value);
      if (!n) return draw();
      push(); S.tabs.forEach((q) => q.nodes.forEach((x) => { if (x.fn === old) x.fn = n; }));
      t.name = n; draw();
    }
  });

  $('bRun').onclick = () => { refresh(); EG.classList.remove('flow'); void EG.getBoundingClientRect(); EG.classList.add('flow'); setTimeout(() => EG.classList.remove('flow'), 1700); };
  $('zIn').onclick = () => { const r = VP.getBoundingClientRect(); zoomAt(1.2, r.left + r.width / 2, r.top + r.height / 2); };
  $('zOut').onclick = () => { const r = VP.getBoundingClientRect(); zoomAt(1 / 1.2, r.left + r.width / 2, r.top + r.height / 2); };
  $('zFit').onclick = fit;
  $('zTidy').onclick = () => { push(); tidy(cur()); draw(); fit(); };
  $('bUndo').onclick = doUndo;
  $('bRedo').onclick = doRedo;
  $('name').onchange = (e) => { push(); S.name = e.target.value.trim() || 'Mein Datenfluss'; later(); };
  $('bNew').onclick = () => { if (confirm('Neues, leeres Projekt beginnen?')) { S = fresh(); undo = []; redo = []; sel = null; draw(); } };
  $('bSave').onclick = () => {
    const a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([JSON.stringify({ dfw: 1, ...S }, null, 2)], { type: 'application/json' }));
    a.download = S.name.replace(/[^\wÄÖÜäöüß-]+/g, '_') + '.json';
    a.click(); URL.revokeObjectURL(a.href); say('Exportiert');
  };
  $('bOpen').onclick = () => $('file').click();
  $('file').onchange = (e) => {
    const f = e.target.files[0];
    if (!f) return;
    f.text().then((s) => { load(JSON.parse(s)); draw(); fit(); say('Geöffnet: ' + f.name); }).catch((x) => say('Fehler: ' + x.message));
    e.target.value = '';
  };
  EX.forEach((x, i) => $('examples').add(new Option(x.n, i)));
  $('examples').onchange = (e) => { if (e.target.value !== '') example(+e.target.value); e.target.value = ''; };
  $('bTheme').onclick = () => {
    const d = document.documentElement, v = d.dataset.theme === 'dark' ? 'light' : 'dark';
    d.dataset.theme = v;
    try { localStorage.setItem('dfw.theme', v); } catch (x) { /* ignorieren */ }
  };
  $('bHelp').onclick = () => alert('Datenfluss-Werkstatt\n\n• Baustein links anklicken oder ins Diagramm ziehen\n• Vom rechten Punkt eines Bausteins zum linken Punkt eines anderen ziehen\n• Hintergrund ziehen = verschieben, Mausrad = zoomen\n• Entf löscht, Strg+Z / Strg+Y macht rückgängig / wiederholt\n• „+ Funktion“ legt eine eigene Funktion an; Eingaben = Parameter, Ausgabe = Ergebnis\n• Tabelle unten: Formeln mit = (z. B. =SUMME(A1:A3))\n• Alles wird automatisch im Browser gespeichert; Speichern/Öffnen nutzt JSON-Dateien.');

  /* ---------- Tabelle ---------- */
  let g = '<tr><th></th>' + Array.from({ length: COLS }, (_, c) => `<th>${colL(c + 1)}</th>`).join('') + '</tr>';
  for (let r = 1; r <= ROWS; r++) g += `<tr><td>${r}</td>${Array.from({ length: COLS }, (_, c) => `<td data-a="${colL(c + 1)}${r}"></td>`).join('')}</tr>`;
  $('grid').innerHTML = g;
  const pick = (a) => { SC = a; $('ref').value = a; $('fx').value = S.cells[a] ?? ''; refresh(); };
  $('grid').addEventListener('click', (e) => { const td = e.target.closest('td[data-a]'); if (td) pick(td.dataset.a); });
  $('fx').onchange = (e) => {
    push();
    const v = e.target.value;
    v === '' ? delete S.cells[SC] : (S.cells[SC] = v);
    refresh();
  };
  $('bCellClear').onclick = () => { push(); delete S.cells[SC]; $('fx').value = ''; refresh(); };
  $('bCellRef').onclick = () => { const R = VP.getBoundingClientRect(), [x, y] = toWorld(R.left + R.width / 2, R.top + R.height / 2); addNode({ t: 'cell' }, x - 88, y - 20); };
  $('bCellGraph').onclick = () => { const v = $('fx').value; v[0] === '=' ? convert(v) : say('Die Zelle enthält keine Formel (beginnt mit =)'); };

  /* ---------- Start ---------- */
  try {
    const th = localStorage.getItem('dfw.theme');
    document.documentElement.dataset.theme = th || (matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light');
    const raw = localStorage.getItem(LS);
    if (raw) load(JSON.parse(raw));
  } catch (e) { S = fresh(); }
  window.addEventListener('beforeunload', save);
  window.addEventListener('resize', later);
  syncFns(); palette(); draw(); pick('A1');
})();
