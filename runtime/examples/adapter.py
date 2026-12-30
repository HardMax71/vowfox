"""One fieldless, untimed decision from Integr8sCode. The host owns the payloads."""

from dataclasses import dataclass
from enum import StrEnum
import json
from typing import TextIO


class Status(StrEnum):
    QUEUED = "Queued"
    SCHEDULED = "Scheduled"
    RUNNING = "Running"
    COMPLETED = "Completed"
    FAILED = "Failed"
    TIMEOUT = "Timeout"
    CANCELLED = "Cancelled"
    ERROR = "Error"


class Operation(StrEnum):
    REQUEST = "Api.Cancel"
    APPLY = "Scheduler.ApplyCancel"
    SCHEDULED = "Pod.Scheduled"
    RUNNING = "Pod.Running"
    COMPLETED = "Pod.Completed"
    FAILED = "Pod.Failed"
    TIMED_OUT = "Pod.TimedOut"
    ERROR = "Submission.Error"


class Work(StrEnum):
    REQUEST = "Bus.RequestCancel"
    COMPLETED = "Bus.Completed"
    FAILED = "Bus.Failed"
    TIMEOUT = "Bus.Timeout"
    STORED = "Bus.ResultStored"


class Refusal(StrEnum):
    TERMINAL = "Terminal"
    IGNORED = "Ignored"


@dataclass(frozen=True)
class Result:
    stdout: str
    stderr: str
    exit_code: int


@dataclass(frozen=True)
class Observation:
    execution_id: str
    operation: Operation
    result: Result | None = None


@dataclass(frozen=True)
class Decision:
    status: Status
    work: tuple[Work, ...]
    refusal: Refusal | None = None


def decide(write: TextIO, read: TextIO, before: Status, op: Operation) -> Decision:
    print(json.dumps({"state": before, "event": op}), file=write, flush=True)
    reply = json.loads(read.readline())
    # This boundary deliberately rejects a new field, clock, stack or multi-answer turn.
    match reply:
        case {"fields": {}, "stack": [], "wakeInMs": None, "answers": [answer],
              "requests": requests, "state": state} if reply["fields"] == {}:
            if answer["decision"] == "reject" and not requests and state == before:
                return Decision(before, (), Refusal(answer["reason"]))
            if (answer["decision"] == "commit" and answer["state"] == state
                    and answer["fields"] == {} and answer["requests"] == requests
                    and all(item["fields"] == {} for item in requests)):
                return Decision(Status(state), tuple(Work(item["port"]) for item in requests))
    raise ValueError(f"unexpected execution reply: {reply}")


@dataclass(frozen=True)
class Publication:
    execution_id: str
    port: Work
    status: Status
    result: Result | None


@dataclass
class Execution:
    execution_id: str
    status: Status
    result: Result | None = None

    def apply(self, before: Status, observation: Observation, decision: Decision) -> list[Publication]:
        if self.execution_id != observation.execution_id or self.status != before:
            raise ValueError("stale or unrelated snapshot, read the execution again")
        if decision.refusal:
            return []
        # A request that leaves the status alone never writes back the snapshot.
        if self.status != decision.status:
            self.status = decision.status
            self.result = observation.result
        return [Publication(self.execution_id, port, self.status, self.result) for port in decision.work]
