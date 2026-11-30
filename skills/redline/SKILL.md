---
name: redline
description: Review this session's Responses (or a markdown file) inline in the browser, then act on each Redline. Usage /redline [file|dir].
license: Apache-2.0
disable-model-invocation: true
---

# redline

1. Detect the Host: pass `--host codex` when running in Codex; otherwise pass `--host claude`.
2. Run `node <skill base directory>/bin/redline.js start [file] --host <host>` (base directory shown as "Base directory for this skill" on load) via Bash. It prints a Review id and URL, then returns. Pass `[file]` only if the user gave one; a directory is valid (its top-level `*.md` files become the Responses, newest is the base).
   For phone review, set `REDLINE_BIND_ADDRESS` to the computer's reachable address; the CLI prints a token URL and exits after 30 minutes idle. Set `REDLINE_TIMEOUT` to change that idle limit in milliseconds.
3. Run `node <skill base directory>/bin/redline.js wait <id>` via Bash. If the Host limits shell calls, pass `--timeout <ms>` below that limit. On exit 3 or a Host timeout, repeat the wait with the same id.
4. Read stdout:
   - Payload: the markdown with each Redline inlined as CriticMarkup; the first line is the legend. A `[reply]` comment after another comment adds a Reply in order; `[reply to resolved, Round N: "…"]` answers a note that remains Resolved. Continue to step 5.
   - `CANCELLED`: say so and stop.
   - `NO_CHANGES`: say so and stop.
   - Exit 2: no Response found; ask the user for a file.
   - Exit 1: remote review timed out; report the timeout and stop.
5. Address every Redline at its Anchor, applying it to the file if one was given (the newest `.md` for a directory), else to the selected Responses, then present the revised result. A comment is an instruction about its highlighted text, not text to insert.
   If the Payload contains carries, return one cohesive rewritten Response integrating each carried point at its target.
6. Treat the `Unanchored:` list and any trailing note as general feedback and apply it across the whole document.

Done when each Redline, each Unanchored entry, and the note are reflected in the revision. The user may run `/redline` again on the result for another Review.
