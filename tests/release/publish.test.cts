const assert = require("node:assert/strict")
const { test } = require("node:test")
const release = require("../../release/publish.cts")

const sha = "a".repeat(40)
const tag = "v1.2.3"
const repo = { owner: "owner", repo: "vowfox" }
const names = ["vow-linux-x86_64", "vow-linux-x86_64.tar.gz", "vow-linux-x86_64-full",
  "vow-macos-arm64.tar.gz", "vow-linux-arm64.tar.gz"]
const files = names.flatMap(name => [name, name + ".sha256"])
const digest = "d".repeat(64)

function setup() {
  process.env.TAG = tag
  process.env.NOTES = "release notes"
  process.env.CHECKSUMS = files.map(name => digest + "  " + name).join("\n")
  process.env.GH_REPO = "owner/vowfox"
  const draft = {
    id: 100, draft: true, tag_name: tag, author: { login: "github-actions[bot]" },
    prerelease: false, target_commitish: sha,
    assets: files.map(name => ({ name, state: "uploaded", digest: "sha256:" + digest })),
  }
  const updates = []
  const checks = []
  const repos = {
    getCommit: async () => ({ data: { sha } }),
    getRelease: async () => ({ data: draft }),
    getLatestRelease: async () => ({ data: draft }),
    updateRelease: async update => {
      updates.push(update)
      return { data: { ...draft, ...update } }
    },
  }
  const git = { listMatchingRefs: async () => ({ data: [] }) }
  const github = { rest: { repos, git }, paginate: async () => [draft] }
  const exec = { exec: async (command, args) => { checks.push([command, ...args]); return 0 } }
  const policy = release({ context: { repo, sha }, github, exec })
  return { policy, draft, repos, git, updates, checks }
}

test("all downloads require attestations for this commit and signer", async () => {
  const { policy, checks } = setup()
  await policy.prepare()
  assert.equal(checks.length, 5)
  for (const command of checks) {
    assert(command.includes("--deny-self-hosted-runners"))
    assert(command.includes("owner/vowfox/.github/workflows/release.yml"))
    assert(command.includes("refs/heads/main"))
    assert(command.includes(sha))
  }
})

test("a draft with different owner cannot be resumed", async () => {
  const { policy, draft, updates } = setup()
  draft.author.login = "another-user"
  await assert.rejects(policy.prepare())
  assert.deepEqual(updates, [])
})

test("a mismatched digest prevents publication", async () => {
  const { policy, draft, updates } = setup()
  draft.assets[0].digest = "sha256:" + "e".repeat(64)
  await assert.rejects(policy.publish(draft.id), /Uploaded files differ/)
  assert.deepEqual(updates, [])
})

test("a superseded run cannot publish", async () => {
  const { policy, repos, updates } = setup()
  repos.getCommit = async () => ({ data: { sha: "b".repeat(40) } })
  await assert.rejects(policy.publish(100), /superseded/)
  assert.deepEqual(updates, [])
})

test("publish before promotion and verify each immutable asset", async () => {
  const { policy, draft, git, updates, checks } = setup()
  await policy.publish(draft.id)
  assert.deepEqual(updates, [{ ...repo, release_id: 100, draft: false, make_latest: "false" }])
  draft.draft = false
  draft.immutable = true
  git.listMatchingRefs = async () => ({ data: [{ ref: "refs/tags/" + tag, object: { sha } }] })
  await policy.promote(draft.id)
  assert.equal(checks.filter(command => command[2] === "verify-asset").length, 10)
  assert.deepEqual(updates[1], { ...repo, release_id: 100, make_latest: "true" })
})

test("only the current immutable release can receive new notes", async () => {
  const { policy, draft, updates } = setup()
  await assert.rejects(policy.refresh())
  draft.draft = false
  draft.immutable = true
  await policy.refresh()
  assert.deepEqual(updates, [{ ...repo, release_id: 100, body: "release notes" }])
})
