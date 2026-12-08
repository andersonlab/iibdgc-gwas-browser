/* Client-side viewer for the per-gene and per-signal plots from the IIBDGC GWAS.
   All data comes from genes.js, so this runs happily from file:// too.

   Two things can be looked up, through one search box and one browse panel:
     - a gene: the regional plots for every signal it was nominated at, then
       its colocalisation direction-of-effect plot.
     - a signal (index variant) or a genomic range: its regional plots and the
       candidate effector genes nominated there. */

(function () {
  var DATA = window.GENE_DATA;
  var GENES = DATA.genes;            // [name, doeHeight, [signals], highPriority, nomination]
  var PRIORITY_TITLE = 'High-priority candidate effector gene: rank 1 at one of its ' +
    'signals, or nominated by Mendelian randomisation or exome sequencing';

  var VARIANTS = DATA.signals;       // [id, chr, pos, [genes], [plots], class, region, [cs], [exonic]]
  var REGIONS = DATA.regions;        // [label, chr, start, end, [signals], [cs]]
  var RP = DATA.rpPlots;             // [file, pheno, hasColocPanels, w, h]
  var CS = DATA.csSets;              // [region, signal, trait, n, purity, leadPIP, lead, r2, vars]
  var CS_SHOWN = 12;                 // variants listed before "show all"
  var DOE_WIDTH = DATA.doe.width;    // every direction-of-effect plot is 3779 px wide
  var MAX_SUGGESTIONS = 40;
  var PHENO_LABEL = {ibd: 'IBD', cd: 'CD', uc: 'UC'};

  // Phenotype assignment of a signal (Supplementary Table 2 likelihood modelling). The two
  // IBD classes differ only in whether the CD and UC effect sizes differ, so
  // lists and filters group them as IBD and the signal page spells them out.
  var CLASS_GROUP = {CD: 'CD', UC: 'UC', IBDu: 'IBD', IBDs: 'IBD'};
  var CLASS_TITLE = {
    CD: 'Associated with CD only',
    UC: 'Associated with UC only',
    IBDu: 'Associated with CD and UC, no evidence for different effect sizes',
    IBDs: 'Associated with CD and UC, with evidence for different effect sizes'
  };
  var CLASS_LONG = {
    CD: 'CD only',
    UC: 'UC only',
    IBDu: 'CD and UC, same effect size',
    IBDs: 'CD and UC, different effect sizes'
  };

  var search = document.getElementById('search');
  var suggestions = document.getElementById('suggestions');
  var searchBlock = document.getElementById('searchBlock');
  var viewer = document.getElementById('viewer');

  var browseToggle = document.getElementById('browseToggle');
  var browsePanel = document.getElementById('browsePanel');
  var browseModes = document.getElementById('browseModes');
  var browseFilters = document.getElementById('browseFilters');
  var keyStrip = document.getElementById('keyStrip');
  var browseList = document.getElementById('browseList');
  var browseCount = document.getElementById('browseCount');

  var matches = [];        // current suggestion list: {t:'g'|'v', i: index}
  var active = -1;         // highlighted suggestion index
  var sized = [];          // images on screen, with their natural dimensions

  document.getElementById('geneCount').textContent = GENES.length;
  document.getElementById('doeCount').textContent =
    GENES.filter(function (g) { return g[1]; }).length;
  document.getElementById('variantCount').textContent = VARIANTS.length;

  function doeUrl(gene) {
    return DATA.doe.dir + '/' + encodeURIComponent(gene) + DATA.doe.suffix;
  }

  function rpUrl(file) {
    return DATA.rp.dir + '/' + encodeURIComponent(file);
  }

  function commas(n) { return (+n).toLocaleString('en-GB'); }

  // Regional plots for a gene: everything plotted at any of its signals.
  function genePlots(entry) {
    return entry[2].filter(function (vi) { return VARIANTS[vi][4].length; });
  }

  function hasPlots(entry) { return !!(entry[1] || genePlots(entry).length); }

  /* ---------- query parsing ---------- */

  // A query is read as a position, range, variant id or chromosome if it looks
  // like one; anything else is a gene name. Commas and spaces in coordinates
  // are ignored, so "chr1:67,240,275" and "chr1: 67240275" both work.
  function parseLocus(raw) {
    var q = raw.trim().replace(/[,\s]/g, '');
    if (!q) return null;
    var m;
    // A region label, as used in both Supplementary Table 2 and Supplementary Table 5.
    if (/^(?:\d{1,2}|[XYM])_\d+_\d+$/i.test(q)) return {kind: 'region', label: q.toUpperCase()};
    if ((m = /^(?:chr)?([0-9]{1,2}|[XYM]):(\d+)-(\d+)$/i.exec(q)))
      return {kind: 'range', chr: m[1].toUpperCase(), from: +m[2], to: +m[3]};
    if ((m = /^(?:chr)?([0-9]{1,2}|[XYM]):(\d+)(:[ACGT]*(?::[ACGT]*)?)?$/i.exec(q)))
      return {kind: 'variant', chr: m[1].toUpperCase(), pos: m[2],
              suffix: (m[3] || '').toUpperCase()};
    if ((m = /^chr([0-9]{1,2}|[XYM])$/i.exec(q)))
      return {kind: 'chrom', chr: m[1].toUpperCase()};
    if (/^\d{4,}$/.test(q)) return {kind: 'pos', pos: q};
    return null;
  }

  function variantMatches(v, locus) {
    var chr = v[1].toUpperCase();
    switch (locus.kind) {
      case 'region':
        return v[6] >= 0 && REGIONS[v[6]][0].toUpperCase() === locus.label;
      case 'range':
        return chr === locus.chr && v[2] >= locus.from && v[2] <= locus.to;
      case 'chrom':
        return chr === locus.chr;
      case 'pos':
        return String(v[2]).indexOf(locus.pos) === 0;
      case 'variant':
        if (chr !== locus.chr) return false;
        if (String(v[2]).indexOf(locus.pos) !== 0) return false;
        if (!locus.suffix) return true;
        return v[0].toUpperCase().indexOf('CHR' + locus.chr + ':' + v[2] + locus.suffix) === 0;
    }
    return false;
  }

  // A region matches its own label, and any coordinate query falling inside it.
  function regionMatches(r, locus) {
    var chr = r[1].toUpperCase();
    switch (locus.kind) {
      case 'region': return r[0].toUpperCase() === locus.label;
      case 'chrom': return chr === locus.chr;
      case 'range': return chr === locus.chr && r[2] <= locus.to && r[3] >= locus.from;
      case 'variant': return chr === locus.chr && r[2] <= +locus.pos && r[3] >= +locus.pos;
      case 'pos': return r[2] <= +locus.pos && r[3] >= +locus.pos;
    }
    return false;
  }

  function findMatches(query) {
    var out = [];
    var locus = parseLocus(query);
    if (locus) {
      var i;
      for (i = 0; i < VARIANTS.length; i++) {
        if (variantMatches(VARIANTS[i], locus)) out.push({t: 'v', i: i});
      }
      for (i = 0; i < REGIONS.length; i++) {
        if (regionMatches(REGIONS[i], locus)) out.push({t: 'r', i: i});
      }
      return out;
    }
    // Gene names: prefix matches first, then substring matches.
    var q = query.trim().toUpperCase();
    if (!q) return out;
    var prefix = [], inner = [];
    for (var j = 0; j < GENES.length; j++) {
      var pos = GENES[j][0].toUpperCase().indexOf(q);
      if (pos === 0) prefix.push({t: 'g', i: j});
      else if (pos > 0) inner.push({t: 'g', i: j});
    }
    return prefix.concat(inner);
  }

  /* ---------- labels ---------- */

  function tag(text, title, cls) {
    var t = document.createElement('span');
    t.className = 'tag' + (cls ? ' ' + cls : '');
    t.textContent = text;
    if (title) t.title = title;
    return t;
  }

  // How the gene was nominated, from Table S8. A gene can have more than one.
  var NOMINATION = [
    [1, 'coloc', 'Nominated through colocalisation analysis'],
    [2, 'MR', 'Nominated through Mendelian randomisation'],
    [4, 'exonic', 'Nominated through the integration of validated exonic variants']
  ];

  function nominationTags(entry) {
    return NOMINATION.filter(function (n) { return entry[4] & n[0]; })
                     .map(function (n) { return tag(n[1], n[2], 'nomination'); });
  }

  // Gene name with the matched part emphasised, plus tags for what it has.
  function geneLabel(entry, query) {
    var frag = document.createDocumentFragment();
    var name = document.createElement('span');
    name.className = 'gene';
    var pos = query ? entry[0].toUpperCase().indexOf(query) : -1;
    if (pos < 0) {
      name.textContent = entry[0];
    } else {
      name.appendChild(document.createTextNode(entry[0].slice(0, pos)));
      var hit = document.createElement('b');
      hit.textContent = entry[0].slice(pos, pos + query.length);
      name.appendChild(hit);
      name.appendChild(document.createTextNode(entry[0].slice(pos + query.length)));
    }
    frag.appendChild(name);
    if (entry[3]) frag.appendChild(tag('high priority', PRIORITY_TITLE));
    nominationTags(entry).forEach(function (t) { frag.appendChild(t); });
    if (!hasPlots(entry)) frag.appendChild(tag('no plots', 'No plot was produced for this gene', 'muted'));
    return frag;
  }

  function regionSpan(r) {
    return 'chr' + r[1] + ':' + commas(r[2]) + '-' + commas(r[3]);
  }

  function regionLabel(r) {
    var frag = document.createDocumentFragment();
    var name = document.createElement('span');
    name.className = 'gene';
    name.textContent = r[0];
    frag.appendChild(name);
    frag.appendChild(tag(r[4].length + (r[4].length === 1 ? ' signal' : ' signals'),
      'Independent association signals in this region', 'muted'));
    if (r[5].length) frag.appendChild(tag(r[5].length + ' CS',
      r[5].length + ' fine-mapped credible sets in this region'));
    return frag;
  }

  function variantLabel(v) {
    var frag = document.createDocumentFragment();
    var name = document.createElement('span');
    name.className = 'gene';
    name.textContent = v[0];
    frag.appendChild(name);
    if (v[5]) frag.appendChild(tag(CLASS_GROUP[v[5]], CLASS_TITLE[v[5]], 'class'));
    var n = v[3].length;
    frag.appendChild(tag(n ? n + (n === 1 ? ' gene' : ' genes') : 'no gene',
      n ? 'Candidate effector genes at this signal' : 'No candidate effector gene nominated', 'muted'));
    if (v[4].some(function (i) { return RP[i][2]; }))
      frag.appendChild(tag('coloc', 'The regional plot includes colocalisation panels'));
    else if (!v[4].length)
      frag.appendChild(tag('no plot', 'No regional plot for this signal', 'muted'));
    if (v[8].length) frag.appendChild(tag('exonic', 'An exonic variant is in LD with this signal'));
    return frag;
  }

  /* ---------- suggestions ---------- */

  function renderSuggestions() {
    suggestions.innerHTML = '';
    if (!search.value.trim()) {
      hideSuggestions();
      return;
    }

    if (!matches.length) {
      var none = document.createElement('li');
      none.className = 'empty';
      none.textContent = 'Nothing matches "' + search.value.trim() + '"';
      suggestions.appendChild(none);
    } else {
      var shown = matches.slice(0, MAX_SUGGESTIONS);
      var q = search.value.trim().toUpperCase();
      var lastType = null;
      shown.forEach(function (m, i) {
        if (m.t !== lastType) {
          var head = document.createElement('li');
          head.className = 'group';
          head.textContent = m.t === 'g' ? 'Genes' : (m.t === 'r' ? 'Regions' : 'Signals');
          suggestions.appendChild(head);
          lastType = m.t;
        }
        var li = document.createElement('li');
        li.setAttribute('role', 'option');
        li.setAttribute('aria-selected', i === active ? 'true' : 'false');
        li.dataset.index = i;
        li.appendChild(m.t === 'g' ? geneLabel(GENES[m.i], q)
                     : m.t === 'r' ? regionLabel(REGIONS[m.i])
                     : variantLabel(VARIANTS[m.i]));
        suggestions.appendChild(li);
      });

      if (matches.length > shown.length) {
        var more = document.createElement('li');
        more.className = 'empty';
        more.textContent = '+ ' + (matches.length - shown.length) + ' more, keep typing to narrow';
        suggestions.appendChild(more);
      }
    }

    suggestions.hidden = false;
    search.setAttribute('aria-expanded', 'true');
  }

  function hideSuggestions() {
    suggestions.hidden = true;
    search.setAttribute('aria-expanded', 'false');
    active = -1;
  }

  function moveActive(delta) {
    var limit = Math.min(matches.length, MAX_SUGGESTIONS);
    if (!limit) return;
    active = (active + delta + limit) % limit;
    renderSuggestions();
    var el = suggestions.querySelector('[aria-selected="true"]');
    if (el) el.scrollIntoView({ block: 'nearest' });
  }

  function choose(m) {
    if (!m) return;
    if (m.t === 'g') selectGene(GENES[m.i]);
    else if (m.t === 'r') selectRegion(REGIONS[m.i]);
    else selectVariant(VARIANTS[m.i]);
  }

  search.addEventListener('input', function () {
    matches = findMatches(search.value);
    active = matches.length ? 0 : -1;
    renderSuggestions();
  });

  search.addEventListener('keydown', function (e) {
    if (e.key === 'ArrowDown') { e.preventDefault(); moveActive(1); }
    else if (e.key === 'ArrowUp') { e.preventDefault(); moveActive(-1); }
    else if (e.key === 'Enter') {
      if (active >= 0 && matches[active]) { e.preventDefault(); choose(matches[active]); }
    } else if (e.key === 'Escape') { hideSuggestions(); }
  });

  suggestions.addEventListener('mousedown', function (e) {
    var li = e.target.closest('li[data-index]');
    if (!li) return;
    e.preventDefault();                       // keep focus in the input
    choose(matches[+li.dataset.index]);
  });

  document.addEventListener('click', function (e) {
    if (!searchBlock.contains(e.target)) hideSuggestions();
  });

  /* ---------- browse ---------- */

  // Unannotated ENSG identifiers would swamp the "E" group, so they get their own.
  var ENSG = 'ENSG';
  var mode = 'genes';
  var classFilter = 'all';      // signals only: all | CD | UC | IBD
  var groups = {genes: {}, variants: {}, regions: {}};
  var keys = {genes: [], variants: [], regions: []};

  GENES.forEach(function (entry, i) {
    var key = entry[0].toUpperCase().indexOf(ENSG) === 0 ? ENSG : entry[0][0].toUpperCase();
    (groups.genes[key] = groups.genes[key] || []).push(i);
  });
  keys.genes = Object.keys(groups.genes).filter(function (k) { return k !== ENSG; }).sort();
  if (groups.genes[ENSG]) keys.genes.push(ENSG);

  function byChromosome(keys) {
    return keys.sort(function (a, b) {
      var na = +a, nb = +b;
      if (isNaN(na) && isNaN(nb)) return a < b ? -1 : 1;
      if (isNaN(na)) return 1;
      if (isNaN(nb)) return -1;
      return na - nb;
    });
  }

  VARIANTS.forEach(function (v, i) {
    (groups.variants[v[1]] = groups.variants[v[1]] || []).push(i);
  });
  keys.variants = byChromosome(Object.keys(groups.variants));

  REGIONS.forEach(function (r, i) {
    (groups.regions[r[1]] = groups.regions[r[1]] || []).push(i);
  });
  keys.regions = byChromosome(Object.keys(groups.regions));

  function keyLabel(key) {
    return mode === 'genes' ? (key === ENSG ? 'ENSG' : key) : 'chr' + key;
  }

  // Members of a group after the class filter, which only applies to signals.
  function members(key) {
    var all = groups[mode][key] || [];
    if (mode !== 'variants' || classFilter === 'all') return all;
    return all.filter(function (i) { return CLASS_GROUP[VARIANTS[i][5]] === classFilter; });
  }

  function showGroup(key) {
    keyStrip.querySelectorAll('.letter').forEach(function (b) {
      b.setAttribute('aria-selected', b.dataset.key === key ? 'true' : 'false');
    });

    browseList.innerHTML = '';
    browseList.className = mode === 'genes' ? 'gene-grid' : 'gene-grid wide-cells';
    var list = members(key);
    list.forEach(function (i) {
      var b = document.createElement('button');
      b.type = 'button';
      b.className = 'gene-chip';
      if (mode === 'genes') {
        b.appendChild(geneLabel(GENES[i], ''));
        b.addEventListener('click', function () { selectGene(GENES[i]); });
      } else if (mode === 'regions') {
        b.appendChild(regionLabel(REGIONS[i]));
        b.addEventListener('click', function () { selectRegion(REGIONS[i]); });
      } else {
        b.appendChild(variantLabel(VARIANTS[i]));
        b.addEventListener('click', function () { selectVariant(VARIANTS[i]); });
      }
      browseList.appendChild(b);
    });

    var n = list.length;
    browseCount.textContent =
      mode === 'variants'
        ? n + ' ' + (classFilter === 'all' ? 'signals' : classFilter + ' signals') +
          ' on chromosome ' + key
      : mode === 'regions'
        ? n + ' regions on chromosome ' + key
        : n + ' genes ' + (key === ENSG ? 'with no gene symbol (Ensembl IDs)'
                                        : 'starting with ' + key);
  }

  function buildStrip() {
    var selected = keyStrip.querySelector('[aria-selected="true"]');
    selected = selected && selected.dataset.key;
    keyStrip.innerHTML = '';
    var available = keys[mode].filter(function (key) { return members(key).length; });
    available.forEach(function (key) {
      var b = document.createElement('button');
      b.type = 'button';
      b.className = 'letter';
      b.dataset.key = key;
      b.setAttribute('role', 'tab');
      b.setAttribute('aria-selected', 'false');
      b.textContent = keyLabel(key);
      b.title = members(key).length + (mode === 'variants' ? ' signals' : ' genes');
      keyStrip.appendChild(b);
    });
    showGroup(available.indexOf(selected) >= 0 ? selected : available[0]);
  }

  function setMode(next) {
    mode = next;
    browseModes.querySelectorAll('button').forEach(function (b) {
      b.setAttribute('aria-selected', b.dataset.mode === next ? 'true' : 'false');
    });
    browseFilters.hidden = next !== 'variants';
    buildStrip();
  }

  browseFilters.addEventListener('click', function (e) {
    var b = e.target.closest('button[data-class]');
    if (!b || b.dataset.class === classFilter) return;
    classFilter = b.dataset.class;
    browseFilters.querySelectorAll('button').forEach(function (x) {
      x.setAttribute('aria-selected', x.dataset.class === classFilter ? 'true' : 'false');
    });
    buildStrip();
  });

  browseModes.addEventListener('click', function (e) {
    var b = e.target.closest('button[data-mode]');
    if (b && b.dataset.mode !== mode) setMode(b.dataset.mode);
  });

  keyStrip.addEventListener('click', function (e) {
    var b = e.target.closest('.letter');
    if (b) showGroup(b.dataset.key);
  });

  function setBrowseOpen(open) {
    browsePanel.hidden = !open;
    searchBlock.classList.toggle('browsing', open);
    browseToggle.setAttribute('aria-expanded', open ? 'true' : 'false');
    browseToggle.textContent = open ? 'Hide list' : 'Browse genes, signals and regions';
    if (open) {
      hideSuggestions();
      if (!keyStrip.children.length) setMode(mode);
    }
  }

  browseToggle.addEventListener('click', function () {
    setBrowseOpen(browsePanel.hidden);
  });

  /* ---------- examples on the landing page ---------- */

  // [signal, [genes to show as chips], trailing note]
  var EXAMPLES = [
    {
      title: 'Clear signals with no colocalisation',
      note: 'A convincing association peak, but nothing colocalised and no effector gene ' +
            'was nominated.',
      items: [
        ['chr11:76582714:G:A', [],
         'a shared CD and UC effect, with significantly different effect sizes'],
        ['chr1:12057844:A:G', [],
         'a shared CD and UC effect, with no significantly different effect sizes'],
        ['chr2:217051329:T:G', [],
         'a shared CD and UC effect, with no significantly different effect sizes']
      ]
    },
    {
      title: 'Colocalisation nominating one gene',
      note: 'The QTL peak sits under the GWAS peak, prioritising a single effector gene.',
      items: [
        ['chr17:42345821:G:C', ['STAT3'], 'colocalising in all three phenotypes'],
        ['chr16:57591318:G:A', ['ADGRG5'], 'a CD-only signal']
      ]
    },
    {
      title: 'Several genes nominated at one signal',
      note: 'More than one gene colocalises, so the plot carries a QTL panel for each.',
      items: [
        ['chr2:218120526:G:C', ['AAMP', 'ARPC2', 'CXCR1', 'CXCR2'], ''],
        ['chr19:48703417:G:A', ['FUT2', 'MAMSTR', 'NTN5', 'RASIP1'], '']
      ]
    }
  ];

  function findGene(name) {
    for (var i = 0; i < GENES.length; i++) {
      if (GENES[i][0] === name) return GENES[i];
    }
    return null;
  }

  function findSignal(id) {
    for (var i = 0; i < VARIANTS.length; i++) {
      if (VARIANTS[i][0] === id) return VARIANTS[i];
    }
    return null;
  }

  function buildExamples() {
    var host = document.getElementById('examples');
    var intro = document.createElement('p');
    intro.className = 'examples-intro';
    intro.textContent = 'Examples';
    host.appendChild(intro);

    EXAMPLES.forEach(function (group) {
      var wrap = document.createElement('div');
      wrap.className = 'example-group';

      var head = document.createElement('p');
      head.className = 'example-head';
      head.innerHTML = '<b>' + group.title + '</b> ' + group.note;
      wrap.appendChild(head);

      group.items.forEach(function (item) {
        var signal = findSignal(item[0]);
        if (!signal) return;                // never advertise a signal we cannot show
        var row = document.createElement('p');
        row.className = 'example-item';

        var link = document.createElement('button');
        link.type = 'button';
        link.className = 'example-link mono';
        link.textContent = item[0];
        link.title = 'Show this signal';
        link.addEventListener('click', function () { selectVariant(signal); });
        row.appendChild(link);

        // Genes use the same chip as the signal and gene pages, so a chip means
        // the same thing everywhere: click it for that gene.
        item[1].forEach(function (name) {
          var gene = findGene(name);
          if (!gene) return;
          var chip = document.createElement('button');
          chip.type = 'button';
          chip.className = 'chip';
          chip.textContent = name;
          chip.title = 'Show plots for ' + name;
          chip.addEventListener('click', function () { selectGene(gene); });
          row.appendChild(chip);
        });

        if (item[2]) {
          var text = document.createElement('span');
          text.textContent = item[2];
          row.appendChild(text);
        }
        wrap.appendChild(row);
      });

      host.appendChild(wrap);
    });
  }

  buildExamples();

  /* ---------- building plots ---------- */

  // One image in a frame, sized from its known source dimensions so the page
  // reserves the right space before a large PNG has finished downloading.
  function imageBlock(url, naturalWidth, naturalHeight, alt) {
    var frame = document.createElement('div');
    frame.className = 'image-frame loading';

    var link = document.createElement('a');
    link.href = url;
    link.target = '_blank';
    link.rel = 'noopener';
    link.title = 'Open the full-resolution PNG in a new tab';

    var img = document.createElement('img');
    img.className = 'plot';
    img.alt = alt;
    img.src = url;
    img.addEventListener('load', function () { frame.classList.remove('loading'); });
    img.addEventListener('error', function () {
      frame.classList.remove('loading');
      frame.classList.add('failed');
      frame.textContent = 'Could not load ' + url;
    });

    link.appendChild(img);
    frame.appendChild(link);
    sized.push({el: img, w: naturalWidth, h: naturalHeight, frame: frame});
    return frame;
  }

  // Every view opens the same way: what kind of thing this is, its identifier,
  // and a plain-language note.
  function viewHeading(kind, id, note, tags) {
    var head = document.createElement('p');
    head.className = 'view-head';

    var label = document.createElement('span');
    label.className = 'view-head-kind';
    label.textContent = kind + ':';
    head.appendChild(label);

    var name = document.createElement('span');
    name.className = 'mono big';
    name.textContent = id;
    head.appendChild(name);

    (tags || []).forEach(function (t) { head.appendChild(t); });

    if (note) {
      var extra = document.createElement('span');
      extra.className = 'view-head-note';
      extra.textContent = note;
      head.appendChild(extra);
    }
    return head;
  }

  function sectionHeading(title) {
    var head = document.createElement('div');
    head.className = 'section-head';
    var h = document.createElement('h2');
    h.textContent = title;
    head.appendChild(h);
    return head;
  }

  // Each regional block needs a unique id so its buttons can point at the
  // panel they swap; a page can carry one block per signal.
  var blockSeq = 0;

  // A signal is plotted once per phenotype it was analysed in, so the
  // phenotypes become a toggle over one image rather than stacked copies.
  // Whether the plot carries colocalisation panels varies by phenotype, so
  // both the label and the caption are rebuilt on each switch.
  function regionalBlock(v, context) {
    var block = document.createElement('section');
    block.className = 'plot-block';

    var bar = document.createElement('div');
    bar.className = 'block-bar';

    var label = document.createElement('p');
    label.className = 'block-label';
    bar.appendChild(label);

    var frameHolder = document.createElement('div');
    frameHolder.className = 'block-frame';
    frameHolder.id = 'plotPanel' + (++blockSeq);
    frameHolder.setAttribute('role', 'tabpanel');

    // The buttons name the phenotype but not what it selects, so the group
    // carries a visible legend as well as the accessible name.
    var group = document.createElement('div');
    group.className = 'pheno-group';
    var legend = document.createElement('span');
    legend.className = 'pheno-group-label';
    legend.textContent = 'Phenotype:';
    group.appendChild(legend);

    var buttons = document.createElement('div');
    buttons.className = 'pheno-toggle';
    buttons.setAttribute('role', 'tablist');
    buttons.setAttribute('aria-label', 'Phenotype');
    group.appendChild(buttons);

    var order = ['cd', 'uc', 'ibd'];
    var byPheno = {};
    v[4].forEach(function (i) { byPheno[RP[i][1]] = i; });

    var caption = document.createElement('p');
    caption.className = 'caption';

    function show(pheno) {
      buttons.querySelectorAll('button').forEach(function (b) {
        b.setAttribute('aria-selected', b.dataset.pheno === pheno ? 'true' : 'false');
      });
      var p = RP[byPheno[pheno]];
      frameHolder.innerHTML = '';
      sized = sized.filter(function (s) { return s.frame.parentNode !== frameHolder; });
      frameHolder.appendChild(imageBlock(rpUrl(p[0]), p[3], p[4],
        PHENO_LABEL[pheno] + ' regional plot for ' + v[0]));
      sizeImages();

      label.innerHTML = '<span class="mono">' + v[0] + '</span>';
      if (p[2]) label.appendChild(tag('coloc', 'Includes colocalisation panels'));

      caption.textContent = PHENO_LABEL[pheno] + ' GWAS association across the region, ' +
        'points coloured by r² with the index variant (purple diamond). ' +
        (p[2] ? 'Below it, one panel for each gene that colocalises with this signal in ' +
                'the ' + PHENO_LABEL[pheno] + ' GWAS (PP.H4 ≥ 0.8), ordered by PP.H4. ' +
                'Each panel shows the QTL association for the dataset with the highest ' +
                'PP.H4 for that gene. The title gives the gene, the QTL dataset and cell ' +
                'type or condition, the PP.H4, and the r² between the coloc QTL lead ' +
                'variant and the GWAS index variant ("lead r²"). The QTL lead is ' +
                'highlighted, and the variants are coloured by r² with the GWAS index ' +
                'variant, the same reference as the top panel. Where the QTL lead was ' +
                'not in the IIBDGC genotype data, the most significant QTL variant ' +
                'present was used as a proxy, labelled "proxy r²". All colocalising ' +
                'datasets for each gene are listed in Supplementary Table 8 and ' +
                'Source Data 7. '
              : 'Nothing colocalised with this signal in the ' + PHENO_LABEL[pheno] +
                ' GWAS, so there are no QTL panels. ') +
        'The gene track is at the bottom. ' + (context || '') +
        'Click the plot for the full-resolution image.';
    }

    var available = order.filter(function (p) { return byPheno[p] !== undefined; });
    available.forEach(function (pheno) {
      var b = document.createElement('button');
      b.type = 'button';
      b.className = 'pheno';
      // aria-selected is only meaningful on a role=tab, and these were plain
      // buttons in an unlabelled div, so screen readers ignored the state.
      b.setAttribute('role', 'tab');
      b.setAttribute('aria-controls', frameHolder.id);
      b.dataset.pheno = pheno;
      b.textContent = PHENO_LABEL[pheno];
      b.title = RP[byPheno[pheno]][2] ? 'Has colocalisation panels' : 'GWAS panel only';
      b.addEventListener('click', function () { show(pheno); });
      buttons.appendChild(b);
    });
    bar.appendChild(group);

    block.appendChild(bar);
    block.appendChild(frameHolder);
    block.appendChild(caption);
    show(available[0]);
    return block;
  }

  /* ---------- gene view ---------- */

  function chipRow(label, items) {
    var row = document.createElement('p');
    row.className = 'chip-row';
    var lab = document.createElement('span');
    lab.className = 'chip-row-label';
    lab.textContent = label;
    row.appendChild(lab);
    items.forEach(function (item) {
      var b = document.createElement('button');
      b.type = 'button';
      b.className = 'chip' + (item.muted ? ' muted' : '');
      b.textContent = item.text;
      if (item.title) b.title = item.title;
      b.addEventListener('click', item.onClick);
      row.appendChild(b);
    });
    return row;
  }

  function selectGene(entry) {
    if (!entry) return;
    startView(entry[0]);

    var n = entry[2].length;
    viewer.appendChild(viewHeading('Gene', entry[0],
      n ? 'nominated at ' + n + ' signal' + (n === 1 ? '' : 's') : '',
      (entry[3] ? [tag('high priority', PRIORITY_TITLE)] : []).concat(nominationTags(entry))));

    if (entry[2].length) {
      viewer.appendChild(chipRow(entry[2].length === 1 ? 'Signal' : 'Signals',
        entry[2].map(function (vi) {
          return {text: VARIANTS[vi][0], title: 'Show this signal',
                  onClick: function () { selectVariant(VARIANTS[vi]); }};
        })));
    }

    var plotted = genePlots(entry);
    if (plotted.length) {
      viewer.appendChild(sectionHeading('Regional association'));
      plotted.forEach(function (vi) {
        viewer.appendChild(regionalBlock(VARIANTS[vi],
          'The plot covers the whole signal, so any colocalisation panels are for every ' +
          'gene that colocalised there, not only ' + entry[0] + '. '));
      });
    }

    if (entry[1]) {
      viewer.appendChild(sectionHeading('Colocalisation direction of effect'));
      var block = document.createElement('section');
      block.className = 'plot-block';
      block.appendChild(imageBlock(doeUrl(entry[0]), DOE_WIDTH, entry[1],
        'Colocalisation direction-of-effect plot for ' + entry[0]));
      var caption = document.createElement('p');
      caption.className = 'caption';
      caption.textContent = 'Direction of effect for ' + entry[0] + ' at each signal ' +
        'where it colocalises. There is one block per GWAS signal, titled with the gene ' +
        'and the index variant. Within a block, columns are the IBD phenotypes in which ' +
        'the gene colocalises (CD, IBD, UC), and rows are colocalising QTL datasets and ' +
        'conditions, grouped into cell types by the strip on the right. For each variant ' +
        'in LD with the GWAS index variant (r² ≥ 0.6, European samples) and present in ' +
        'both the QTL and the GWAS data, we computed the Wald ratio, β_QTL / β_GWAS. ' +
        'Points show the mean of these ratios. Bars show the 2.5-97.5% quantiles across ' +
        'variants, not a confidence interval. Red (mean > 0): the allele that increases ' +
        'disease risk also increases gene expression or protein level. Blue (mean < 0): ' +
        'it decreases expression or protein levels. The dotted line marks zero. Click ' +
        'the plot for the full-resolution image.';
      block.appendChild(caption);
      viewer.appendChild(block);
    }

    if (!entry[1]) {
      note('No colocalisation direction-of-effect plot was produced for ' + entry[0] +
        '. Most genes without one were nominated by Mendelian randomisation or exome ' +
        'sequencing rather than by colocalisation.' +
        (plotted.length ? '' : ' Nor is any of its signals among the 619 that were plotted.'));
    }

    finishView(entry[0]);
  }

  /* ---------- credible sets ---------- */

  function pip(x) {
    if (x >= 0.995) return '1.00';
    return x >= 0.01 ? x.toFixed(2) : '<0.01';
  }

  // One row per variant: id, position, PIP.
  function credibleSetTable(variants) {
    var table = document.createElement('table');
    table.className = 'cs-table';
    table.innerHTML = '<thead><tr><th>Variant</th><th class="num">Position</th>' +
      '<th class="num">PIP</th></tr></thead>';
    var body = document.createElement('tbody');

    function addRow(row) {
      var tr = document.createElement('tr');
      if (row[3]) tr.className = 'lead';

      var name = document.createElement('td');
      name.className = 'mono';
      name.textContent = row[0];
      if (row[3]) name.appendChild(tag('lead', 'Highest posterior probability in this set'));
      tr.appendChild(name);

      var pos = document.createElement('td');
      pos.className = 'mono num';
      pos.textContent = commas(row[1]);
      tr.appendChild(pos);

      var prob = document.createElement('td');
      prob.className = 'num';
      prob.textContent = pip(row[2]);
      tr.appendChild(prob);
      body.appendChild(tr);
    }

    variants.slice(0, CS_SHOWN).forEach(addRow);
    table.appendChild(body);

    if (variants.length > CS_SHOWN) {
      var more = document.createElement('button');
      more.type = 'button';
      more.className = 'ghost show-all';
      more.textContent = 'Show all ' + variants.length + ' variants';
      more.addEventListener('click', function () {
        variants.slice(CS_SHOWN).forEach(addRow);
        more.remove();
      });
      var wrap = document.createDocumentFragment();
      wrap.appendChild(table);
      wrap.appendChild(more);
      return wrap;
    }
    return table;
  }

  // `context` is the view the block is being shown in: a signal page says how
  // the set relates to that signal, a region page says which signal it maps to.
  function credibleSetBlock(set, context) {
    var block = document.createElement('section');
    block.className = 'cs-block';

    var bar = document.createElement('p');
    bar.className = 'block-label';
    bar.innerHTML = '<b>' + set[2] + '</b> credible set &middot; ' + set[3] +
      ' variant' + (set[3] === 1 ? '' : 's') + ' &middot; purity ' + set[4] +
      ' &middot; lead PIP ' + pip(set[5]);
    block.appendChild(bar);

    var note = document.createElement('p');
    note.className = 'caption standalone';
    var signal = set[1] >= 0 ? VARIANTS[set[1]] : null;
    if (context === 'signal') {
      // The set was fine-mapped around its own lead, which is often not the
      // signal's index variant, so say which and how tightly they are linked.
      note.textContent = signal && set[6] === signal[0]
        ? 'The set lead is this signal.'
        : 'Fine-mapped around ' + set[6] + ', which is in LD with this signal at r² = ' +
          (set[7] === '' ? 'unknown' : set[7]) + '.';
    } else if (signal) {
      note.appendChild(document.createTextNode('Lead ' + set[6] + '. Is linked to signal '));
      var link = document.createElement('button');
      link.type = 'button';
      link.className = 'chip';
      link.textContent = signal[0];
      link.addEventListener('click', function () { selectVariant(signal); });
      note.appendChild(link);
      note.appendChild(document.createTextNode(set[7] === '' ? '.' : ' at r² = ' + set[7] + '.'));
    } else {
      note.textContent = 'Lead ' + set[6] + '. This set is not linked to any of ' +
        'the independent signals, so it appears only here.';
    }
    block.appendChild(note);

    block.appendChild(credibleSetTable(set[8]));
    return block;
  }

  /* ---------- variant view ---------- */

  function selectVariant(v) {
    if (!v) return;
    startView(v[0]);

    viewer.appendChild(viewHeading('Signal', v[0],
      'chromosome ' + v[1] + ' at ' + commas(v[2]) + (v[5] ? '. ' + CLASS_LONG[v[5]] : '')));

    if (v[6] >= 0) {
      var region = REGIONS[v[6]];
      viewer.appendChild(chipRow('Region', [{
        text: region[0],
        title: region[4].length + ' signals, ' + region[5].length + ' credible sets',
        onClick: function () { selectRegion(region); }
      }]));
    }

    if (v[3].length) {
      viewer.appendChild(chipRow(v[3].length === 1 ? 'Candidate effector gene'
                                                   : 'Candidate effector genes',
        v[3].map(function (gi) {
          var g = GENES[gi];
          return {text: g[0], muted: !hasPlots(g),
                  title: hasPlots(g) ? 'Show plots for ' + g[0] : g[0] + ' has no plot',
                  onClick: function () { selectGene(g); }};
        })));
    } else {
      note('No candidate effector gene was nominated at this signal in Supplementary Table 8.');
    }

    if (v[8].length) {
      viewer.appendChild(sectionHeading('Exonic variant in LD'));
      var list = document.createElement('div');
      list.className = 'exonic-list';
      v[8].forEach(function (e) {
        var row = document.createElement('p');
        row.className = 'example-item';
        var id = document.createElement('span');
        id.className = 'mono';
        id.textContent = e[0];
        row.appendChild(id);
        if (e[1]) {
          var aa = document.createElement('span');
          aa.className = 'mono aa';
          aa.textContent = e[1];
          row.appendChild(aa);
        }
        var note = document.createElement('span');
        note.textContent = e[0] === v[0] ? 'the signal itself' : 'r² = ' + e[2] + ' with this signal';
        row.appendChild(note);
        list.appendChild(row);
      });
      viewer.appendChild(list);
      var exNote = document.createElement('p');
      exNote.className = 'caption standalone';
      exNote.textContent = 'From Supplementary Table 10: this signal may be driven by the ' +
        'exonic variant above rather than by regulatory variation.';
      viewer.appendChild(exNote);
    }

    if (v[7].length) {
      viewer.appendChild(sectionHeading(v[7].length === 1 ? 'Fine mapping'
                                                          : 'Fine mapping (' + v[7].length + ' credible sets)'));
      v[7].forEach(function (ci) { viewer.appendChild(credibleSetBlock(CS[ci], 'signal')); });
      if (v[6] >= 0 && REGIONS[v[6]][5].length > v[7].length) {
        var more = REGIONS[v[6]][5].length - v[7].length;
        note('This region holds ' + more + ' further credible set' + (more === 1 ? '' : 's') +
          ' not linked to any index variant. They are listed on the region page.');
      }
    }

    if (v[4].length) {
      viewer.appendChild(sectionHeading('Regional association'));
      viewer.appendChild(regionalBlock(v, ''));
    } else {
      note('No regional plot was produced for this signal. It is listed in Supplementary ' +
        'Table 8 but is not among the 619 independent signals that were plotted.');
    }

    finishView(v[0]);
  }

  /* ---------- region view ---------- */

  // A region holds its signals and its credible sets side by side: a set need
  // not correspond to any index variant, so neither is subordinate to the other.
  function selectRegion(r) {
    if (!r) return;
    startView(r[0]);

    viewer.appendChild(viewHeading('Region', r[0],
      regionSpan(r) + ', ' + ((r[3] - r[2]) / 1e6).toFixed(2) + ' Mb'));

    if (r[4].length) {
      viewer.appendChild(sectionHeading(r[4].length === 1 ? 'Signal' : 'Signals'));
      var rows = document.createElement('div');
      rows.className = 'gene-grid region-list';
      r[4].forEach(function (vi) {
        var b = document.createElement('button');
        b.type = 'button';
        b.className = 'gene-chip';
        b.appendChild(variantLabel(VARIANTS[vi]));
        b.addEventListener('click', function () { selectVariant(VARIANTS[vi]); });
        rows.appendChild(b);
      });
      viewer.appendChild(rows);
    } else {
      note('No independent association signal was reported in this region.');
    }

    if (r[5].length) {
      viewer.appendChild(sectionHeading(r[5].length === 1 ? 'Fine mapping'
                                                          : 'Fine mapping (' + r[5].length + ' credible sets)'));
      r[5].forEach(function (ci) { viewer.appendChild(credibleSetBlock(CS[ci], 'region')); });
    } else {
      note('This region was not fine-mapped: fine mapping was run on 170 of the regions, ' +
        'where the data had the power to resolve a credible set.');
    }

    finishView(r[0]);
  }

  /* ---------- shared view plumbing ---------- */

  function note(text) {
    var p = document.createElement('p');
    p.className = 'caption standalone';
    p.textContent = text;
    viewer.appendChild(p);
  }

  function startView(label) {
    search.value = label;
    hideSuggestions();
    setBrowseOpen(false);
    sized = [];
    viewer.innerHTML = '';
  }

  // Colons are legal in a fragment, so keep them readable: #chr1:1337898:A:G
  function hashFor(label) {
    return '#' + encodeURIComponent(label).replace(/%3A/g, ':');
  }

  // Every URL the app writes keeps the path it was loaded with, so opening
  // /index.html leaves it in every link that gets copied afterwards. Drop it
  // once at startup. Left alone on file://, where the filename is the document.
  if (location.protocol.indexOf('http') === 0 && /\/index\.html$/.test(location.pathname)) {
    history.replaceState(null, '', location.pathname.replace(/index\.html$/, '') +
      location.search + location.hash);
  }

  function finishView(label) {
    searchBlock.classList.add('compact');
    document.getElementById('main').classList.add('wide');
    viewer.hidden = false;
    sizeImages();
    window.scrollTo(0, 0);
    // Each view gets its own history entry, so Back returns to the signal or
    // gene you came from rather than skipping to where you started.
    if (decodeURIComponent(location.hash.slice(1)) !== label) {
      history.pushState(null, '', hashFor(label));
    }
  }

  // Source images are far wider than any screen, so each is scaled to the width
  // of its frame, keeping its own aspect ratio.
  function sizeImages() {
    sized.forEach(function (s) {
      var width = Math.max(240, s.frame.clientWidth - 20);
      s.el.style.width = width + 'px';
      s.el.style.height = Math.round(width * s.h / s.w) + 'px';
    });
  }

  window.addEventListener('resize', sizeImages);

  /* ---------- back to the search-only view ---------- */

  function resetView() {
    sized = [];
    viewer.hidden = true;
    viewer.innerHTML = '';
    search.value = '';
    matches = [];
    hideSuggestions();
    setBrowseOpen(false);
    searchBlock.classList.remove('compact');
    document.getElementById('main').classList.remove('wide');
  }

  document.getElementById('homeLink').addEventListener('click', function (e) {
    e.preventDefault();
    resetView();
    if (location.hash) history.pushState(null, '', location.pathname + location.search);
    search.focus();
  });

  /* ---------- deep links ---------- */

  function fromHash() {
    var name = decodeURIComponent(location.hash.slice(1));
    if (!name) return false;
    var i;
    if (name.indexOf(':') > 0) {
      for (i = 0; i < VARIANTS.length; i++) {
        if (VARIANTS[i][0].toUpperCase() === name.toUpperCase()) {
          selectVariant(VARIANTS[i]); return true;
        }
      }
      return false;
    }
    if (/^(?:\d{1,2}|[XYM])_\d+_\d+$/i.test(name)) {
      for (i = 0; i < REGIONS.length; i++) {
        if (REGIONS[i][0].toUpperCase() === name.toUpperCase()) {
          selectRegion(REGIONS[i]); return true;
        }
      }
      return false;
    }
    for (i = 0; i < GENES.length; i++) {
      if (GENES[i][0].toUpperCase() === name.toUpperCase()) { selectGene(GENES[i]); return true; }
    }
    return false;
  }

  // Back and forward move between hashes, which fires hashchange; an empty
  // hash means we have stepped back past the first view.
  window.addEventListener('hashchange', function () {
    if (!location.hash) resetView();
    else fromHash();
  });

  if (!fromHash()) search.focus();
})();
