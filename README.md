# Redline

Redline adds a `/redline` skill for reviewing an agent's response in a browser.

## Install

Install from this repository with:

```sh
npx skills add Isaac12x/redline
```

Choose the Redline skill when prompted. Claude Code and Codex use their normal skill stores: `~/.claude/skills` and `~/.codex/skills`.

Run `/redline` to review the current session's Responses, or `/redline path/to/file.md` to review a file.

## Connector Entry (claude.ai and ChatGPT)

Redline also works as a remote MCP app. Add **https://redline-connector.ialbetsram.workers.dev/mcp** in the host's custom connector/app settings; choose **No authentication**. No account or server-side conversation storage is used. In Claude, open **Settings → Connectors → Your plugins → Add → Add custom connector**, then enter a name and the MCP server URL. In ChatGPT, open **Plugins → Add (+) → Add custom MCP server**, enter a unique name and the endpoint under **Server URL**, select **No authentication**, then choose **Create as a plugin**. After a Worker update, refresh the connector's tools in ChatGPT. Custom MCP access depends on your plan and workspace policy.

Ask the model to redline its response. It opens the Review inline; Submit sends the CriticMarkup edit Payload as your next message, and the agent uses it to produce one cohesive rewritten Response. If the host refuses, Redline copies the Payload so you can paste it. For another Round, ask the model to redline its revised response and pass the Resolved notes from the previous Payload as `history`.

### Deploy the connector

From the repository root, run:

```sh
node connector/build.js
npx wrangler deploy --config connector/wrangler.jsonc
```

Use the Worker URL shown by Wrangler as the custom MCP endpoint. The manual verification checklist is in `docs/connector-manual-checklist.md` in the source checkout.

The Chrome Extension remains available as an alternative Entry. In a source checkout, run `npm ci` and `node extension/build.js`, then open `chrome://extensions`, enable Developer mode, choose **Load unpacked**, and select the `extension/` folder. Its buttons open the review in the chat page; on unsupported sites, select text and use the toolbar button to open a separate review tab.

## Carry points forward

When reviewing more than one Response, choose **Carry** to keep the latest Response as the base and bring selected points from earlier Responses into it. On desktop, select a point, choose **Carry selected text**, then click a caret or selection in the latest Response; ⌘⇧C starts a carry from the keyboard. On touch screens, long-press a point, choose **Carry selected text**, then tap its target. Add an optional note to explain how the point should be integrated. Submit sends the edit Payload; the agent uses it to produce one cohesive rewritten Response.

Carry is available in CLI and Remote review, the Chrome Extension on supported sites, and Connector Entry on claude.ai and ChatGPT when the model passes earlier Responses. The Extension's generic fallback and the Share app review only the supplied text, so Carry is hidden there. With multiple Responses, **Concat** keeps the existing Draft workflow.
