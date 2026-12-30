<h1 align="center">
  <img src="docs/src/assets/fox.svg" width="88" height="88" alt=""><br>
  Vowfox
</h1>

<p align="center">
  <a href="https://github.com/HardMax71/vowfox/releases/latest"><img src="https://img.shields.io/github/v/release/HardMax71/vowfox?filter=v*&amp;label=Vowfox&amp;color=e55011" alt="Latest Vowfox release"></a>
  <a href="https://github.com/HardMax71/vowfox/releases/tag/monograph-v1.0"><img src="https://img.shields.io/badge/monograph-v1.0-466781" alt="Monograph v1.0"></a>
  <a href="https://github.com/HardMax71/vowfox/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/HardMax71/vowfox/ci.yml?branch=main&amp;label=build" alt="Build status"></a>
</p>

Vowfox checks business rules before you ship them. You write the rule and the outcome you expect in a `.fox` file, and it finds an input where they disagree. It also finds inputs where two rules overlap. Use it for approval limits, refunds, deadlines, retries, handoffs and duplicate events. It can also generate the rule as Python, Scala or Rust, or print test cases for a service you already have.

Try it in the [playground](https://vowfox-site.fly.dev/playground/) or run the [latest release](https://github.com/HardMax71/vowfox/releases/latest). It includes Z3, so there's nothing else to install. On Linux x86-64:

```sh
gh release download -R HardMax71/vowfox -p vowfox-linux-x86_64.tar.gz &&
gh release verify-asset -R HardMax71/vowfox vowfox-linux-x86_64.tar.gz &&
tar xzf vowfox-linux-x86_64.tar.gz && cd vowfox-linux-x86_64 && ./vowfox check examples/handoff.fox
```

If you're a coding agent, [llms.txt](https://vowfox-site.fly.dev/llms.txt) has a check you can run with one curl call. Each archive also has a [skill](https://github.com/HardMax71/vowfox/tree/main/skills/vowfox) and an [MCP server](https://github.com/HardMax71/vowfox/blob/main/integrations/vowfox_mcp.py) for agents, and the [compiler guide](https://vowfox-site.fly.dev/docs/verification/#use-a-coding-agent) shows how to set them up.

[Information and Decisions in Business Processes](scientific-guide/) studies what a process must remember to make the right decision. Chapter 11 works through seven Vowfox programs and their proofs.
