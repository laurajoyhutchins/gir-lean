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


def dependency_components(graph):
    """Return canonical SCC member tuples in prerequisite-first order.

    Iterative Kosaraju traversal avoids Python recursion limits on long chains.
    Edges must refer to explicitly represented nodes, including boundary stubs.
    """
    for node, deps in graph.items():
        if missing := set(deps) - graph.keys():
            raise ValueError(f"Missing prerequisites of {node}: {sorted(missing)}")
    seen, finished = set(), []
    for root in sorted(graph):
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(graph[root]))]
        while stack:
            node, children = stack[-1]
            child = next(children, None)
            if child is None:
                finished.append(node)
                stack.pop()
            elif child not in seen:
                seen.add(child)
                stack.append((child, iter(graph[child])))
    reverse = reverse_graph(graph)
    seen, owner = set(), {}
    for root in reversed(finished):
        if root in seen:
            continue
        group, pending = [], [root]
        seen.add(root)
        while pending:
            node = pending.pop()
            group.append(node)
            for child in reverse[node]:
                if child not in seen:
                    seen.add(child)
                    pending.append(child)
        component = min(group)
        for node in group:
            owner[node] = component
    components = {}
    for node, component in owner.items():
        components.setdefault(component, []).append(node)
    condensed = {component: set() for component in components}
    for node, deps in graph.items():
        condensed[owner[node]].update(owner[d] for d in deps if owner[d] != owner[node])
    return [tuple(sorted(components[c])) for c in topological_order(condensed)]
