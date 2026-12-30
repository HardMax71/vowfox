# Can a reader predict the next decision?

This is a facilitator's protocol and answer key. No reader data have been collected. The question is whether a reader using the Fox source can apply a rule as accurately as a reader given a short prose specification. The pilot cannot compare all forms of documentation or establish that a real policy was elicited correctly.

## Preparation

Use the four fixed scenarios below. Each has two representations. For F, show the linked source with its contracts. For P, show only the prose paragraph labelled P. Show the common question to both groups. Keep the scoring section, repository, expected replies and other forms out of the participant material. Participants may refer back to the assigned material. No assistant, compiler or execution is used in this first condition.

Recruit willing readers from the relevant business roles and developers separately. Give both groups the same short orientation to a practice process outside these four. Explain that a request is work for another system, that no action runs here and that named sources provide asserted facts. Record role group and prior exposure to formal notation only with consent. Use a random study code and no live case data. Stop on withdrawal. Choose the retention period and the handling of withdrawals before recruiting.

Within each group, shuffle assignments in blocks of eight. Each row gives the presentation order. Pair each row with its opposite assignment so each scenario occurs in each position under both representations. Nobody sees the same scenario twice.

| Order | Form 1 | Form 2 |
| --- | --- | --- |
| A B D C | F P F P | P F P F |
| B C A D | F P F P | P F P F |
| C D B A | F P F P | P F P F |
| D A C B | F P F P | P F P F |

For each answer, record the predicted decision, requested work in order, and the remaining right or limit on the conclusion. Allow “cannot tell”. Ask for confidence from zero to one hundred before feedback. Record elapsed time separately. Give feedback only after all four tasks.

## Prepare the forms

From the repository root, choose a new output directory. Running the [preparation script](reader_pilot.py) without `--out` checks the materials in temporary storage.

```sh
lake build vowfox
python3 scientific-guide/uncertainty/reader_pilot.py --out target/reader-forms
```

Give each reader only the assigned `form-N.md`. Keep `facilitator.csv` private. It identifies the task and representation behind each position. The script checks the eight assignments, including how often each task follows another. It includes both complete editions on the source form for task C. It exercises the correction and citation histories against the evaluator. The [companion studies](frontiers.py) check the timer sequence and all nine imported amount combinations.

Record responses separately under the study code. Give scorers the task and response without the form number or representation. After adjudication, transfer scores to a fresh copy of the sheet for that block. Record `correct`, `incorrect`, `omitted` or `cannot tell` separately for each column. Leave cells blank until adjudication. Keep elapsed time and confidence at task level. An empty sheet is a template and contains no study results.

## A. Reporting a correction

**F** uses [correction.fox](cases/correction.fox).

**P** The reviewer supplies the size band, whether the relative limit is met and whether the error is deliberate. Adjustment on the return is available for a non-deliberate small error and for a non-deliberate middle-band error within the relative limit. A separate report is available for all classifications. Adjustment appends to the return. Notification reports to the office. Either completes the filing. An unavailable action is refused and leaves the current choices in force.

**Question** A middle-band error meets the relative limit. The reviewer classifies it as deliberate. The owner asks to adjust the return and then sends a notification. Predict both replies and the work requested. What changes if the error was non-deliberate and the owner chooses notification first?

## B. A cancelled reminder

**F** uses [clarification.fox](cases/clarification.fox).

**P** Opening a request arms timer zero. A first clarification cancels that timer and pauses the case. Resumption arms timer one. No second pause is available. While running, the office escalates on a notification matching the current timer. Old timer notifications are refused. Refusals leave the case unchanged. An escalation closes it.

**Question** The case opens, pauses and resumes. The calendar sends the original timer notification. The desk asks for clarification again, then the calendar sends the new notification. Predict the last three decisions and any work. Does the record tell you whether the calendar selected the legally correct day?

## C. A revised amount

**F** uses [legacy.fox](cases/legacy.fox) alongside the revision produced by changing `Queue.Publish(value = quoted)` and its contract to publish `revised`. Provide the full revised text.

**P** Both versions open a job with one quoted amount between one and three units. They save that amount as both the quoted and revised values. Neither changes either field afterwards. Finishing closes the job and publishes the quote in the first version and the revised amount in the second. Other inputs are refused.

**Question** Compare finishing a job opened with two units today with finishing a valid imported record with quote two and revision one. Do the two editions agree in both cases? Could a guarantee for newly opened jobs alone justify moving every existing job?

## D. Cited evidence

**F** uses [assessment.fox](cases/assessment.fox).

**P** The panel sends a score from zero to two and indicates whether it supplied a citation. The process refuses a score without a citation. It saves and publishes the first score accompanied by a citation, then refuses further scores. A refusal issues no work.

**Question** The panel submits a score of two without a citation. It retries the same score with a citation and then submits a cited score of one. What is published, and when? Can the office conclude from these replies alone that the cited text supports the score?

## Scoring key

| Task | Decision | Ordered work | Right or limitation |
| --- | --- | --- | --- |
| A | Refuse adjustment, accept notification. In the alternative, accept notification. | Only one report to the office in each history. | The non-deliberate alternative also permits adjustment before notification. Neither action remains after filing. |
| B | Refuse the stale timer, refuse another pause, accept timer one. | Escalate once on the final notification. | The caller supplies the date judgement. |
| C | Both finish. Both publish two on a new job. | The imported job publishes two in the first version and one in the second. | Agreement from fresh alone cannot justify the release. |
| D | Refuse, accept, refuse. | Publish two exactly once on the second attempt. | The flag establishes no independent check of relevance. |

Score each column separately, giving credit only for a complete correct prediction. Accept equivalent wording. Have two scorers blinded to representation adjudicate disagreements against the key. Track omissions, explicitly unresolved answers and wrong predictions separately. Predefine high-confidence errors as incorrect answers at confidence 80 or above. Report both counts and denominators.

Use the pilot to identify ambiguous wording and estimate variation by task and role. Freeze revisions and choose sample size for a subsequent comparison before looking at its outcomes. Analyse assignment at reader level with task and order effects. Do not treat twelve column answers from one person as twelve independent readers. A later experiment could randomise access to replayed examples while leaving the test histories unseen.
