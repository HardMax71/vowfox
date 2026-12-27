import handoff from "../../examples/handoff.vow?raw"
import github from "../../examples/advanced/github.vow?raw"
import thumbnails from "../../examples/advanced/thumbnails.vow?raw"
import manufacturing from "../../examples/manufacturing.vow?raw"
import orders from "../../examples/replay/orders.vow?raw"

type Lines = { start: string, count: number }
type Process = {
  name: string
  tab: string
  slip: string
  story: string
  rows: { happens: string, want: string, does: string }[]
  source: string
  correct: string
  mistake: string
  rule: Lines
  brokenRule: Lines
  contract: Lines
  error: string
  pass: string
}

const processes: Process[] = [
  {
    name: "handoff", tab: "AI support", slip: "AI goes silent", source: handoff,
    story: "An AI gets five minutes to answer a support ticket. If it can't, a person should get the ticket.",
    rows: [
      { happens: "The AI answers", want: "Close the ticket", does: "Closes it" },
      { happens: "The AI says it's unsure", want: "Ask a person", does: "Asks a person" },
      { happens: "The AI says nothing for five minutes", want: "Queue it and ask a person", does: "Queues it and tells nobody" },
    ],
    correct: "after 5min -> Queued emit Human.Assign",
    mistake: "after 5min -> Queued",
    rule: { start: "in Waiting {", count: 5 },
    brokenRule: { start: "in Waiting {", count: 5 },
    contract: { start: "contract Timeout", count: 1 },
    error: `error[contract]: rule violates \`Timeout\`
  --> handoff.vow:13:5
   |
13 |     after 5min -> Queued
   |     ^^^^^^^^^^
   = input: Waiting + after 5min
   = expected: Queued, request Human.Assign
   =    found: Queued, no requests
   = contract: handoff.vow:22
   = help: this branch needs to emit \`Human.Assign\`
   = note: this check starts from any record with valid field values`,
    pass: "ok  handoff.vow  (13/13 routes fully covered)",
  },
  {
    name: "github", tab: "Code merge", slip: "Stale approval", source: github,
    story: "A bot merges a pull request when one version has both a passing build and an approval.",
    rows: [
      { happens: "This version is built and approved", want: "Ready to merge", does: "Ready to merge" },
      { happens: "A build for an older version finishes late", want: "Ignore it", does: "Ignores it" },
      { happens: "This version is built, then an approval for a different one arrives", want: "Ignore it", does: "Marks this one ready to merge" },
    ],
    correct: "      matching revision else -> reject StaleReview\n      -> Ready(revision)",
    mistake: "      -> Ready(revision)",
    rule: { start: "in Tested(revision) {", count: 6 },
    brokenRule: { start: "in Tested(revision) {", count: 5 },
    contract: { start: "contract WrongReview", count: 3 },
    error: `error[contract]: rule violates \`WrongReview\`
  --> github.vow:39:7
   |
39 |       -> Ready(revision)
   |       ^^^^^^^^^^^^^^^^^^
   = input: Tested(revision = 1) + Review.Approve(revision = 2)
   = expected: reject StaleReview
   =    found: Ready(revision = 1), no requests
   = contract: github.vow:79
   = note: this check starts from any record with valid field values`,
    pass: "ok  github.vow  (30/30 routes fully covered, 2 examples passed)",
  },
  {
    name: "thumbnails", tab: "Photo storage", slip: "Deleted photo is back", source: thumbnails,
    story: "A seller uploads and deletes product photos. The notices about it can arrive in the wrong order.",
    rows: [
      { happens: "A photo is uploaded", want: "Make a thumbnail", does: "Makes one" },
      { happens: "The photo is deleted", want: "Hide it", does: "Hides it" },
      { happens: "A late upload notice arrives after the delete", want: "Ignore it", does: "Makes a thumbnail of the deleted photo" },
    ],
    correct: `  in Building | Visible | Removed {
    on Storage.Put(position) {
      require position > state.position else -> reject OldNotice
      -> Building(position) emit Jobs.Resize(position)
    }
`,
    mistake: `  in Removed {
    on Storage.Put(position) -> Building(position) emit Jobs.Resize(position)
  }
  in Building | Visible {
    on Storage.Put(position) {
      require position > state.position else -> reject OldNotice
      -> Building(position) emit Jobs.Resize(position)
    }
  }
  in Building | Visible | Removed {
`,
    rule: { start: "in Building | Visible | Removed {", count: 5 },
    brokenRule: { start: "in Removed {", count: 3 },
    contract: { start: "contract IgnoreOldUpload", count: 3 },
    error: `error[contract]: rule violates \`IgnoreOldUpload\`
  --> thumbnails.vow:15:5
   |
15 |     on Storage.Put(position) -> Building(position) emit Jobs.Resize(position)
   |     ^^^^^^^^^^^^^^^^^^^^^^^^
   = input: Removed(position = 1) + Storage.Put(position = 1)
   = expected: reject OldNotice
   =    found: Building(position = 1), request Jobs.Resize(position = 1)
   = contract: thumbnails.vow:55
   = note: this check starts from any record with valid field values`,
    pass: "ok  thumbnails.vow  (12/12 routes fully covered, 2 examples passed)",
  },
  {
    name: "manufacturing", tab: "Factory floor", slip: "Outdated drawing", source: manufacturing,
    story: "A supervisor releases a drawing to the machine. An engineer may have changed it since.",
    rows: [
      { happens: "They release the current revision", want: "Start the job", does: "Starts it" },
      { happens: "They release a different drawing", want: "Refuse", does: "Refuses" },
      { happens: "They release the revision before the change", want: "Refuse", does: "Starts the new one, and nobody released it" },
    ],
    correct: "matching drawing, revision else",
    mistake: "matching drawing else",
    rule: { start: "on Supervisor.Release {", count: 4 },
    brokenRule: { start: "on Supervisor.Release {", count: 4 },
    contract: { start: "contract RejectMismatches", count: 5 },
    error: `error[contract]: rule violates \`RejectMismatches\`
  --> manufacturing.vow:24:7
   |
24 |       -> Queued emit Machine.Queue(drawing, revision)
   |       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
   = input: Awaiting(drawing = 0, revision = 2) + Supervisor.Release(drawing = 0, revision = 1)
   = expected: reject WrongDrawing
   =    found: Queued, request Machine.Queue(drawing = 0, revision = 2)
   = contract: manufacturing.vow:44
   = note: this check starts from any record with valid field values`,
    pass: "ok  manufacturing.vow  (9/9 routes fully covered, 1 example passed)",
  },
  {
    name: "orders", tab: "Shipping", slip: "Ships twice", source: orders,
    story: "A store hears that an order is paid and asks the warehouse to ship it.",
    rows: [
      { happens: "The payment notice arrives", want: "Ship one parcel", does: "Ships one" },
      { happens: "The same notice arrives again", want: "Refuse", does: "Ships a second parcel" },
    ],
    correct: "  otherwise reject AlreadyRequested\n}",
    mistake: `  in Requested {
    on Store.Paid -> Requested emit Warehouse.Ship(order = state.order)
  }
  otherwise reject AlreadyRequested
}`,
    rule: { start: "state Requested", count: 3 },
    brokenRule: { start: "state Requested", count: 6 },
    contract: { start: "contracts complete", count: 1 },
    error: `error[contract]: rule violates the default refusal
  --> orders.vow:11:5
   |
11 |     on Store.Paid -> Requested emit Warehouse.Ship(order = state.order)
   |     ^^^^^^^^^^^^^
   = input: Requested(order = 0) + Store.Paid(order = 0)
   = expected: reject AlreadyRequested
   =    found: Requested(order = 0), request Warehouse.Ship(order = 0)
   = contract: orders.vow:16
   = note: this check starts from any record with valid field values`,
    pass: "ok  orders.vow  (2/2 routes fully covered)",
  },
]

function excerpt(source: string, { start, count }: Lines) {
  const lines = source.split("\n")
  const index = lines.findIndex(line => line.trimStart().startsWith(start))
  if (index < 0) throw new Error(`No line starts with "${start}"`)
  const indent = lines[index].search(/\S/)
  return { first: index + 1, code: lines.slice(index, index + count).map(line => line.slice(indent)).join("\n") }
}

export const cases = processes.map(({ name, tab, slip, story, rows, source, correct, mistake, rule, brokenRule, contract, error, pass }) => {
  const file = name + ".vow"
  const broken = source.replace(correct, mistake)
  const [, line, quoted] = error.match(/^(\d+) \| (.*)$/m) ?? []
  // The compiler doesn't run in the site build, so its recorded output has to match the file.
  if (broken === source || broken.split("\n")[Number(line) - 1] !== quoted)
    throw new Error(`${file} changed. Check the version with the mistake again and update src/cases.ts.`)
  return {
    name, tab, slip, story, rows, file,
    versions: [
      { label: "With the mistake", rule: excerpt(broken, brokenRule), contract: excerpt(broken, contract), marked: Number(line), output: error },
      { label: "Fixed", rule: excerpt(source, rule), contract: excerpt(source, contract), marked: 0, output: pass },
    ],
  }
})
