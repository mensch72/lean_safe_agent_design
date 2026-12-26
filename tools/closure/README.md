# The reading list of a theorem

Lean checks proofs. It does not check that the definitions mean what their names say. This tool
answers the question what one has to read in order to trust a theorem: it collects the definitions
of the project on which the statement of the theorem depends, directly or through other
definitions, and writes them as one page, in an order in which each definition comes after those
that it uses. Proofs are left out, since they do not change what is said; definitions of Lean and
Mathlib are named at the end.

```bash
lake build && lake build Trial      # the tool reads compiled modules; it builds nothing itself
tools/closure/closure.py tools/closure/hier_iff_unique.json /tmp/hier_iff_unique.html
```

| File | Content |
|---|---|
| `Closure.lean` | walks from the statement through the types of the declarations, the bodies of the definitions and the fields of the structures, and writes one JSON file |
| `closure.py` | puts the definitions into the chapters of a topics file and writes a page that works when opened from disk |
| `template.html` | the frame of the page |
| `hier_iff_unique.json` | the topics file of the theorem on the complete power metric without goals (`SafeAgents/GoalFree/HierComplete.lean`) |

`closure.py` stops if a definition is in no chapter or in two, or if a chapter names a definition
on which the theorem does not depend. So a change of the definitions shows here. The page is not
committed; it can be made again at any time. For another theorem, write a topics file of the same
form; the script then lists the definitions that are still in no chapter.
