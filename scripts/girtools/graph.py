"""Shared deterministic graph operations. Edges point to prerequisites."""
from graphlib import TopologicalSorter


def reachable(graph, roots, *, strict=True):
    """Reachable nodes including roots; reject missing prerequisites by default."""
    seen = set()
    pending = list(roots)
    while pending:
        node = pending.pop()
        if node in seen:
            continue
        if strict and node not in graph:
            raise ValueError(f"Missing graph node: {node}")
        seen.add(node)
        pending.extend(graph.get(node, ()))
    return seen


def closure(graph, root):
    return reachable(graph, [root]) - {root}


def reverse_graph(graph):
    reverse = {name: set() for name in graph}
    for name, deps in graph.items():
        for dep in deps:
            reverse.setdefault(dep, set()).add(name)
    return reverse


def topological_order(graph):
    for name, deps in graph.items():
        if missing := set(deps) - graph.keys():
            raise ValueError(f"Missing prerequisites of {name}: {sorted(missing)}")
    return list(TopologicalSorter({n: sorted(graph[n]) for n in sorted(graph)}).static_order())


def critical_path_weights(graph, durations=None):
    """Weighted longest path from each module to a downstream replay consumer."""
    durations = durations or {}
    order = topological_order(graph)
    tail = dict.fromkeys(order, 0.0)
    score = {}
    for name in reversed(order):
        score[name] = durations.get(name, 1.0) + tail[name]
        for dep in graph[name]:
            tail[dep] = max(tail[dep], score[name])
    return score


