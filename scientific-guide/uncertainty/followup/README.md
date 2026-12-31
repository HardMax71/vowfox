# A reminder after two clocks tie

[Opening one job](flow.fox) starts two five-minute waits. A wake is due at the first whole millisecond **after** its deadline. At 300,001 ms A is first in declaration order. It hands the case to a person and starts a minute-long reminder. B is still overdue and must wake at zero delay before the next external event.

The candidate changes both waits to four minutes. That would matter at the start. In this saved case A has already left the original wait and B remains due immediately. The question is whether every later decision and reminder agrees.

Run the experiment in a development checkout.

```sh
lake build vowfox
lake test -- followup
python3 runtime/tests/followup.py .lake/build/bin/vowfox
```

| Checkpoint or edit | Expected result |
| --- | --- |
| The original waits have just started | The remaining times differ. Withhold the replacement. |
| A has handed over and B must wake | Eligible. Five states and 25 transitions include the forced wake. |
| Both reminders are running | Eligible. Closing A at 60,000 ms leaves one millisecond on B. |
| The candidate suppresses the reminder and changes its own contract | B wakes now. After another 60,001 ms the original A requests `Human.Remind`. The candidate omits it. |

[The proof](../../../Fox/Equivalence/Followup.lean) keeps exact ages during the initial forced wakes. After the lock clears, the search can share a state across ages because the step proof covers every concrete age and delay. It compares current periods, delivery order, resets, retained clocks, work and admission across the actual population. The [reload theorem](../../../Fox/Migration/Pending.lean) preserves the concrete clocks in the replacement.

The check requires both versions to use the zone dispatcher with identical fixed offers, no open inputs or journal edits, and successful wake paths that reset the firing clock without first watching another live clock. It can decline a valid change outside this class. A replayed difference can explain a refusal. A failed proof alone leaves the result inconclusive.

The application owns the clock, durable scheduling and atomic publication of the full replacement. No fairness or punctuality of the application follows from agreement on supplied calls.
