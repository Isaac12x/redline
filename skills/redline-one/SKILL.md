---
name: redline-one
description: Open the last assistant response (or a markdown file) in a browser for inline review; returns the user's edits as CriticMarkup. Use when user types /redline-one [file].
disable-model-invocation: true
---

# redline-one

1. Run via Bash with `timeout: 600000` (blocks until user submits):
   `node <skill base directory>/bin/redline.js [file]` (base directory shown as "Base directory for this skill" on load)
   For phone review, set `REDLINE_BIND_ADDRESS` to the computer's reachable address; the CLI prints a token URL to stderr and exits after 30 minutes idle. Set `REDLINE_TIMEOUT` to change that idle limit in milliseconds.
   - No file arg = last assistant text message of this session.
2. stdout is the user's feedback, original markdown with CriticMarkup inline:
   - `{--x--}` delete x
   - `{~~old~>new~~}` replace old with new
   - `{++x++}` insert x there
   - `{==x==}{>>c<<}` comment c on x (instruction, not text to insert)
   - trailing note = general feedback
3. Apply every change at its position (to the file if one was given, else revise your previous response and present it).
4. `CANCELLED` = user cancelled; do nothing, say so. `NO_CHANGES` = no feedback; say so, change nothing.
