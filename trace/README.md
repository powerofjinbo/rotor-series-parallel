# Development records

OpenAI Codex (GPT-6) worked under the contributor's direction. These files contain redacted excerpts of research tool events and full output records from the release checks.

- [search.jsonl](search.jsonl) includes 67 timestamped development events, from literature checks and working propositions to failed and successful Lean and rational runs, edits and paper preparation. Event indices refer to the local session. The working propositions are a preliminary scratch document. The paper supersedes them, in particular the order-two proof and the centered primitive estimate. Some commands use local execution wrappers or temporary files. This is a record of the search, not the reproduction script.
- [verification.jsonl](verification.jsonl) gives the canonical commands for the five final local runs, with start and finish times, elapsed seconds, exit codes and SHA-256 hashes of each main file and output. The corresponding raw outputs are in [record](../record). A local wrapper set the Mathlib environment. The independent Python checks use no external packages.
- [Research diary](../log.md) and [reproduction instructions](../README.md) give the context and the commands to rerun.

Only the scientific work on PC-621 is included. Conversation, unrelated tasks, setup and account operations, third-party excerpts, private identifiers, paths and machine details are omitted or redacted. Long outputs are excerpted. Drafts and diagnostics may contain incorrect or incomplete attempts. The formal supplement is partial. No run of the project's gated checker is represented here.
