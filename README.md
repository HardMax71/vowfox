<h1 align="center">
  <img src="docs/src/assets/fox.svg" width="88" height="88" alt=""><br>
  Vowfox
</h1>

<p align="center">
  <a href="https://github.com/HardMax71/vowfox/releases/latest"><img src="https://img.shields.io/github/v/release/HardMax71/vowfox?color=e55011" alt="Latest release"></a>
  <a href="https://github.com/HardMax71/vowfox/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/HardMax71/vowfox/ci.yml?branch=main&amp;label=build" alt="Build status"></a>
</p>

Vowfox is a language and compiler for business processes. Write your rules and the outcomes you expect in a `.fox` file. If they disagree, the compiler can show you a case where someone would get the wrong answer.

Try it in the [playground](https://vowfox-site.fly.dev/playground/) or run the [latest release](https://github.com/HardMax71/vowfox/releases/latest) on Linux x86-64.

```sh
gh release download -R HardMax71/vowfox -p vowfox-linux-x86_64.tar.gz &&
gh release verify-asset -R HardMax71/vowfox vowfox-linux-x86_64.tar.gz &&
tar xzf vowfox-linux-x86_64.tar.gz && cd vowfox-linux-x86_64 && ./vowfox check examples/handoff.fox
```
