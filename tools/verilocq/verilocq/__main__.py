import argparse
import json

from .bbpssw import example as distillation_example, verify_specification, definitions as distillation_definitions
from .prefix import verify_prefix
from .verifier import Report
from .examples import (audit_pair_orders, audit_teleportation_orders,
                       entanglement_swapping, remote_cnot, teleportation,
                       remote_state_preparation, scheduler_phase_choice)


def main():
    parser = argparse.ArgumentParser(description="Exact LOCC case-study verifier")
    parser.add_argument("--case", choices=("rsp", "phase-choice", "teleportation", "swapping", "remote-cnot", "distillation", "all"), default="all")
    parser.add_argument("--omit", choices=("X", "Z"), help="Delete a correction in the finite examples")
    parser.add_argument("--omit-bilateral-gate", choices=("Alice", "Bob"), help="Delete a local CNOT from distillation")
    parser.add_argument("--json", action="store_true", help="Print one valid JSON document")
    parser.add_argument("--prefix", action="store_true", help="Check distillation first-hit finite prefixes for every n, including actual source/restart replay")
    parser.add_argument("--audit-orders", action="store_true", help="Also check both complete orders in the finite examples")
    args = parser.parse_args()
    factories = {"rsp": remote_state_preparation, "phase-choice": lambda omitted: scheduler_phase_choice(),
                 "teleportation": teleportation, "swapping": entanglement_swapping, "remote-cnot": remote_cnot}
    selected = list(factories) + ["distillation"] if args.case == "all" else [args.case]
    if args.prefix:
        if args.case not in ("distillation", "all"):
            parser.error("--prefix selects the distillation finite-prefix example")
        selected = ["distillation"]
    results = []
    succeeded = True
    for name in selected:
        if name == "distillation" and args.prefix:
            protocol = distillation_example(args.omit_bilateral_gate)
            reports = [verify_prefix(protocol, definitions=distillation_definitions(),
                        family="E_"+kind, accepted="doneA and doneB",
                        target="I" if kind == "pass" else "Bell") for kind in ("pass", "good")]
            verified = all(r.verified for r in reports)
            entry = {"case": name, "program": protocol.name,
                     "status": "VERIFIED" if verified else "NOT_VERIFIED",
                     "mode": reports[0].mode, "prefixes": [r.certificate() for r in reports]}
            results.append(entry); succeeded = succeeded and verified
            if not args.json:
                for report in reports: print(report)
            continue
        if name == "distillation":
            protocol = distillation_example(args.omit_bilateral_gate)
            reports = [verify_specification(protocol, kind) for kind in ("pass", "good")]
            report = Report(protocol.name, reports[0].mode,
                            [o for r in reports for o in r.obligations])
        else:
            case = factories[name](args.omit)
            report = case.verify()
        entry = {"case": name, "program": report.program, "status": report.status,
                 "mode": report.mode, "obligations": report.records()}
        succeeded = succeeded and report.verified
        if args.audit_orders and name in {"teleportation", "swapping", "remote-cnot"}:
            if name == "teleportation":
                audits = audit_teleportation_orders(case)
                entry["audits"] = [{k: v for k, v in a.items() if k != "channel_matrix"} for a in audits]
                succeeded = succeeded and all(a["identity_channel"] for a in audits)
            else:
                audit = audit_pair_orders(case)
                entry["audits"] = audit.records()
                succeeded = succeeded and audit.verified
        results.append(entry)
        if not args.json:
            print(report)
            if "audits" in entry:
                for audit in entry["audits"]:
                    print(audit)
            print()
    if args.json:
        print(json.dumps({"status": "VERIFIED" if succeeded else "NOT_VERIFIED", "case_studies": results}, indent=2))
    return 0 if succeeded else 1


if __name__ == "__main__":
    raise SystemExit(main())
