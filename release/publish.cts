// Executed by actions/github-script. No npm install runs in a job with write access.
const assert = require("node:assert/strict")
const { setTimeout: delay } = require("node:timers/promises")

async function verify(exec, args: string[]) {
  // GitHub indexes release signatures and build attestations asynchronously.
  for (const wait of [2, 4, 8, 16, 32]) {
    if (await exec.exec("gh", args, { ignoreReturnCode: true }) === 0) return
    await delay(wait * 1000)
  }
  await exec.exec("gh", args)
}

module.exports = ({ github, context, core, exec }) => {
  const { TAG: tag, NOTES: body, CHECKSUMS: checksums } = process.env
  assert.match(tag, /^v\d+\.\d+\.\d+$/)
  assert(body?.trim())
  const { repo, sha } = context
  const { repos, git } = github.rest
  const assets = (checksums || "").split("\n").sort()
  const names = assets.map(line => line.split("  ")[1])

  async function current() {
    const { data } = await repos.getCommit({ ...repo, ref: "main" })
    assert.equal(data.sha, sha, "A newer main commit superseded this run")
  }

  async function target() {
    const ref = `tags/${tag}`
    const { data } = await git.listMatchingRefs({ ...repo, ref })
    return data.find(entry => entry.ref === `refs/${ref}`)?.object.sha
  }

  function ownedDraft(release) {
    assert(release.draft && !release.prerelease)
    assert.equal(release.author.login, "github-actions[bot]")
    assert.equal(release.tag_name, tag)
  }

  async function refresh() {
    const { data } = await repos.getLatestRelease(repo)
    assert.equal(data.tag_name, tag)
    assert(data.immutable && !data.draft)
    await current()
    const result = await repos.updateRelease({ ...repo, release_id: data.id, body })
    assert(result.data.immutable)
    assert.equal(result.data.body, body)
  }

  async function prepare() {
    for (const name of names.filter(file => !file.endsWith(".sha256"))) {
      await verify(exec, ["attestation", "verify", `assets/${name}`, "--repo", process.env.GH_REPO, "--deny-self-hosted-runners",
        "--signer-workflow", `${repo.owner}/${repo.repo}/.github/workflows/release.yml`,
        "--source-ref", "refs/heads/main", "--source-digest", sha])
    }
    const releases = await github.paginate(repos.listReleases, repo)
    const matching = releases.filter(item => item.tag_name === tag)
    assert(matching.length <= 1, "Ambiguous release tag")
    const [existing] = matching
    if (existing && !existing.draft) {
      // A retry after publication may only verify the existing release.
      assert(existing.immutable && !existing.prerelease)
      assert.equal(await target(), sha)
      core.setOutput("published", existing.id)
      return
    }
    if (existing) {
      ownedDraft(existing)
      const base = existing.target_commitish
      if (base !== sha) {
        assert.match(base, /^[a-f0-9]{40}$/)
        const comparison = await repos.compareCommits({ ...repo, base, head: sha })
        assert.equal(comparison.data.status, "ahead", "Unrelated draft")
      }
    }
    assert.equal(await target(), undefined, "Tag is already in use")
    await current()
  }

  async function publish(release_id: number) {
    const release = { ...repo, release_id }
    const { data } = await repos.getRelease(release)
    ownedDraft(data)
    assert.equal(data.target_commitish, sha)
    const uploaded = data.assets.map(asset => {
      assert.equal(asset.state, "uploaded")
      assert.match(asset.digest, /^sha256:[0-9a-f]{64}$/)
      return `${asset.digest.slice(7)}  ${asset.name}`
    })
    assert.deepEqual(uploaded.sort(), assets, "Uploaded files differ from tested files")
    await current()
    assert.equal(await target(), undefined, "Tag appeared during upload")
    await repos.updateRelease({ ...release, draft: false, make_latest: "false" })
  }

  async function promote(release_id: number) {
    await verify(exec, ["release", "verify", tag])
    assert.equal(await target(), sha)
    const release = { ...repo, release_id }
    const { data } = await repos.getRelease(release)
    assert.equal(data.tag_name, tag)
    assert(data.immutable && !data.draft && !data.prerelease)
    for (const name of names) {
      await verify(exec, ["release", "verify-asset", tag, `assets/${name}`])
    }
    await current()
    await repos.updateRelease({ ...release, make_latest: "true" })
  }

  return { refresh, prepare, publish, promote }
}
