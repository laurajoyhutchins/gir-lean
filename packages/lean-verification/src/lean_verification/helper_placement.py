"""Advisory no-new-import placement of shared helpers on the existing module DAG."""
from .graph import reachable, reverse_graph, topological_order


class PlacementIndex:
    """Use elaborated visibility for dependencies and project edges for invalidation."""

    def __init__(self, project, report):
        self.modules = project.qualification_modules()
        self.local = project.graph(self.modules)
        topological_order(self.local)
        self.reverse = reverse_graph(self.local)
        self._ancestors = {}
        self._consumers = {}
        self.scope = set(report["modules"])
        raw = report.get("placementImports")
        if (not isinstance(raw, dict)
                or not all(isinstance(n, str) and n and isinstance(deps, list)
                           and all(isinstance(d, str) and d for d in deps)
                           for n, deps in raw.items())):
            raise ValueError("missing elaborated import graph")
        self.imports = {n: set(deps) for n, deps in raw.items()}
        topological_order(self.imports)
        if not self.scope <= self.modules.keys() or not self.scope <= self.imports.keys():
            raise ValueError("placement scope is not in both module graphs")
        # Catch stale discovery artifacts before making a source-placement decision.
        # Lean may insert implicit core imports, but not additional project edges.
        def noncore(names):
            return {n for n in names if n.split(".")[0] not in {"Init", "Lean", "Std", "Lake"}}
        for name in self.modules.keys() & self.imports.keys():
            observed = self.imports[name]
            if (observed & self.modules.keys() != set(self.local[name])
                    or noncore(observed) != noncore(self.modules[name].imports)):
                raise ValueError("compiled and source imports disagree: " + name)

    def ancestors(self, module):
        if module not in self._ancestors:
            self._ancestors[module] = frozenset(reachable(self.imports, [module]))
        return self._ancestors[module]

    def consumers(self, module):
        if module not in self._consumers:
            self._consumers[module] = frozenset(reachable(self.reverse, [module]))
        return self._consumers[module]

    def place(self, owners, requirements):
        member_modules = set(owners.values())
        if len(member_modules) < 2 or not member_modules <= self.scope:
            raise ValueError("requires cross-module members inside discovery scope")
        if (not isinstance(requirements, list)
                or not all(isinstance(r, dict) and set(r) == {"name", "module"}
                           and all(isinstance(r[k], str) and r[k] for k in r)
                           for r in requirements)):
            raise ValueError("missing elaborated helper requirements")
        required = {r["module"] for r in requirements}
        if not required <= self.imports.keys():
            raise ValueError("unresolved helper dependency owner")
        result = {"memberModules": sorted(member_modules), "requiredModules": sorted(required),
                  "importChanges": [], "acceptanceEvidence": False}
        libraries = {self.modules[n].owner for n in member_modules}
        if len(libraries) != 1:
            return {**result, "status": "unsupported", "reason": "cross-library placement is not enabled"}
        # A host must already be visible to every member. Only source modules
        # inside the selected library and discovery scope can be edited.
        common = set.intersection(*(set(self.ancestors(n)) for n in member_modules))
        hosts = sorted(n for n in common & self.scope if self.modules[n].owner in libraries)
        affected_members = set().union(*(self.consumers(n) for n in member_modules))
        feasible = []
        ordering = []
        for host in hosts:
            available = self.ancestors(host)
            if not required <= available:
                continue
            if host in required:
                # A dependency owned by the host needs actual declaration
                # ordering evidence, not merely module-level reachability.
                ordering.append(host)
                continue
            affected = affected_members | self.consumers(host)
            feasible.append((len(affected), host not in member_modules, host, affected))
        if not feasible:
            return {**result, "status": "source-order-required" if ordering else "no-existing-host",
                    "commonHosts": hosts, "sourceOrderHosts": ordering}
        feasible.sort(key=lambda h: h[:3])
        count, _, host, affected = feasible[0]
        return {**result, "status": "placement-candidate", "host": host,
                "hostIsMember": host in member_modules, "affectedModuleCount": count,
                "affectedModules": sorted(affected), "sourceOrderHosts": ordering,
                "alternatives": [{"host": h, "affectedModuleCount": c, "hostIsMember": not other}
                                 for c, other, h, _ in feasible],
                "sourceInsertion": "required", "affectedQualification": "required"}


def cross_module_placements(project, report, limit):
    """Bounded reports; never return a placement as an adoptable source edit."""
    entries = {}
    for group in report["groups"]:
        proposal = group.get("proposal") or {}
        plan = proposal.get("sourcePlan")
        if proposal.get("status") != "kernel-checked" or not isinstance(plan, dict):
            continue
        owners = {m["name"]: m["module"] for m in group["members"]}
        names = [m["name"] for m in plan["members"]]
        if (len(set(owners.values())) < 2 or not 2 <= len(names) <= 8
                or len(set(names)) != len(names) or set(names) != set(owners)
                or proposal.get("helper") != plan["helper"]):
            continue
        entries[(tuple(sorted(owners.items())), plan["helper"])] = plan
    rows = []
    if entries:
        try:
            index = PlacementIndex(project, report)
        except (ValueError, KeyError, TypeError) as exc:
            return {"eligible": len(entries), "limit": limit, "rows": [],
                    "status": "not-verified", "reason": str(exc), "acceptanceEvidence": False}
        for key in sorted(entries)[:limit]:
            owners, helper = key
            plan = entries[key]
            row = {"helper": helper, "members": dict(owners), "sourcePlan": plan}
            try:
                rows.append({**row, **index.place(dict(owners), plan.get("requirements"))})
            except (ValueError, KeyError, TypeError) as exc:
                rows.append({**row, "status": "not-verified", "reason": str(exc),
                             "acceptanceEvidence": False})
    return {"eligible": len(entries), "limit": limit, "rows": rows, "acceptanceEvidence": False}
