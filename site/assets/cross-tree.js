/* One navigation order for the field tree and the previous/next buttons. */
(() => {
  "use strict";

  window.CrossTree = ({ panel, trigger, list, t, esc, icons }) => {
    const wide = matchMedia("(min-width: 1000px)");
    const folded = new Set();
    let lastSelected;
    let pinned = true;

    function sync() {
      trigger.setAttribute("aria-expanded", String(panel.open));
      trigger.setAttribute("aria-label", panel.open ? t("收起问题树", "Hide questions") : t("打开问题树", "Show questions"));
      trigger.title = trigger.getAttribute("aria-label");
    }
    function layout() {
      panel.close();
      if (wide.matches && pinned) panel.open = true;
      sync();
    }
    function close() {
      if (wide.matches) pinned = false;
      panel.close();
      trigger.focus({ preventScroll: true });
      sync();
    }
    trigger.onclick = () => {
      if (panel.open) return close();
      if (wide.matches) {
        pinned = true;
        panel.show();
      } else {
        panel.showModal();
      }
      sync();
    };
    panel.querySelector("#cr-close-queue").onclick = close;
    panel.addEventListener("close", sync);
    wide.addEventListener("change", layout);
    layout();

    function group(rows) {
      const fields = new Map();
      for (const row of rows) {
        const { dep, title } = row.question;
        const field = dep?.trim() || t("未分类", "Unclassified");
        const name = /^《([^》]+)》/.exec(title || "")?.[1];
        const law = name || t("其他题目", "Other questions");
        if (!fields.has(field)) fields.set(field, new Map());
        const laws = fields.get(field);
        if (!laws.has(law)) laws.set(law, []);
        laws.get(law).push(row);
      }
      return fields;
    }

    function render(rows, current, version, leaf) {
      // A file import can finish while the reviewer is navigating the open tree.
      const focused = list.contains(document.activeElement) ? document.activeElement : null;
      const path = focused?.closest("details")?.dataset.path;
      const id = focused?.dataset.question;
      // Read the current DOM before replacing it, including toggles in this same event loop.
      for (const node of list.querySelectorAll("details")) {
        if (node.open) folded.delete(node.dataset.path);
        else folded.add(node.dataset.path);
      }
      const selected = current && version + "/" + current.id;
      const changed = selected !== lastSelected;
      lastSelected = selected;
      const branch = (kind, path, count, children) => {
        const key = JSON.stringify([version, ...path]);
        return '<details class="cr-' + kind + '" data-path="' + esc(key) + '"' +
          (folded.has(key) ? "" : " open") + '><summary>' + icons.down + '<span>' +
          esc(path.at(-1)) + '</span><small>' + count + '</small></summary>' + children + '</details>';
      };
      const ordered = [];
      list.innerHTML = Array.from(group(rows), ([field, laws]) => {
        const start = ordered.length;
        const children = Array.from(laws, ([law, items]) => {
          ordered.push(...items);
          return branch("law", [field, law], items.length, items.map(leaf).join(""));
        }).join("");
        return branch("field", [field], ordered.length - start, children);
      }).join("") || (current ? '<p class="cr-empty">' + t("没有符合筛选的题目。", "No questions match this filter.") + '</p>' : "");

      const active = list.querySelector('[aria-current="true"]');
      if (changed && active) {
        active.closest(".cr-field").open = active.closest(".cr-law").open = true;
        if (panel.open) active.scrollIntoView({ block: "nearest" });
      }
      if (focused && panel.open) {
        const replacement = id ? list.querySelector('[data-question="' + CSS.escape(id) + '"]') :
          list.querySelector('[data-path="' + CSS.escape(path) + '"] > summary');
        const target = replacement?.getClientRects().length ? replacement : panel.querySelector("#cr-close-queue");
        target.focus({ preventScroll: true });
      }
      return ordered;
    }

    return { render, afterSelection() { if (!wide.matches) panel.close(); } };
  };
})();
