<h1 align="center">
  <img src="docs/src/assets/fox.svg" width="88" height="88" alt=""><br>
  Vowfox
</h1>

<p align="center">
  <a href="https://github.com/HardMax71/vowfox/releases/latest"><img src="https://img.shields.io/github/v/release/HardMax71/vowfox?filter=v*&amp;label=Vowfox&amp;color=e55011" alt="Latest Vowfox release"></a>
  <a href="https://github.com/HardMax71/vowfox/releases/tag/monograph-v1.1"><img src="https://img.shields.io/badge/monograph-v1.1-466781" alt="Monograph v1.1"></a>
  <a href="https://github.com/HardMax71/vowfox/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/HardMax71/vowfox/ci.yml?branch=main&amp;label=build" alt="Build status"></a>
</p>

Vowfox checks business rules before you ship them. You write the rule and the outcome you expect in a `.fox` file, and it finds an input where they disagree. It also finds inputs where two rules overlap. Use it for approval limits, refunds, deadlines, retries, handoffs and duplicate events. Any application can send observations to the executable and read the complete decisions over standard streams. You can also print test cases for an existing service.

Try it in the [playground](https://vowfox-site.fly.dev/playground/) or run the [latest release](https://github.com/HardMax71/vowfox/releases/latest). It includes Z3, so there's nothing else to install. On Linux x86-64:

```sh
gh release download -R HardMax71/vowfox -p vowfox-linux-x86_64.tar.gz &&
gh release verify-asset -R HardMax71/vowfox vowfox-linux-x86_64.tar.gz &&
tar xzf vowfox-linux-x86_64.tar.gz && cd vowfox-linux-x86_64 && ./vowfox check examples/handoff.fox
```
