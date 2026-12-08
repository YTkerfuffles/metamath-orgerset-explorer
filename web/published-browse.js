/* Published statements use the pages generated from this database revision. */
const PublishedBrowse = (() => {
  async function read(directory, filename, signal) {
    const response = await fetch(directory + filename + '.gz', {signal});
    if (!response.ok) throw new Error('Could not read the published ' + filename + '.');
    return new Response(response.body.pipeThrough(new DecompressionStream('gzip'))).text();
  }

  async function load(directory, signal) {
    const [index, native_html] = await Promise.all([
      read(directory, 'index.json', signal).then(JSON.parse),
      read(directory, 'mmtheorems.html', signal),
    ]);
    const positions = new Map(index.map(([label], position) => [label, position]));

    async function page(request, signal) {
      let filename = request.filename || 'mmtheorems.html';
      let navigation, search;
      if (request.action === 'statement' || request.action === 'index' && request.query) {
        const query = request.query?.trim();
        let position = positions.get(request.label ?? query);
        if (position === undefined && request.action === 'index') {
          const term = query.toLowerCase();
          const matches = [];
          for (let i = 0; i < index.length; i++) {
            const [label, , description] = index[i];
            if (label.toLowerCase().includes(term) || description.toLowerCase().includes(term)) matches.push(i);
          }
          if (!matches.length) return {html: '<p>No statements match this search.</p>'};
          const offset = Math.max(0, Math.min(request.offset || 0, matches.length - 1));
          position = matches[offset];
          search = {query, index: offset, count: matches.length, label: index[position][0]};
        }
        if (position === undefined) throw new Error('Unknown assertion: ' + request.label);
        const [label, kind] = index[position];
        navigation = {label, kind, number: position + 1,
          previous: index[position - 1]?.[0], next: index[position + 1]?.[0]};
        filename = navigation.number + '.html';
      }
      return {native_html: filename === 'mmtheorems.html' ? native_html : await read(directory, filename, signal),
        navigation, search, fragment: request.fragment};
    }
    return {page, initial: {native_html, assertion_labels: Array.from(positions.keys())}};
  }

  return {load};
})();
