"""GIR-specific input-domain policy for the common manifest."""
from lean_verification.input_manifest import InputManifest as EngineManifest, walk, hashes
from .policy import requires_kernel

TOOL_FILES = {"lean-toolchain", "lakefile.lean", "lake-manifest.json", ".gitignore"}
FROZEN = "docs/verification/frozen-acceptance-source-manifest.json"


def source_paths(root):
    return {p.relative_to(root).as_posix() for p in walk(root)
            if p.suffix == ".lean" or p.is_relative_to(root / "vendor")} | {FROZEN}


def gir_policy(root, tracked, inventory):
    inventory = {p for p in inventory if not p.startswith("packages/lean-verification/") or p in tracked}
    sources = frozenset({p for p in inventory if p.endswith(".lean")
                         or p.startswith("vendor/")} | {FROZEN})
    tools = frozenset({p for p in inventory if p.startswith(("scripts/", "packages/lean-verification/"))
                       and not p.endswith(".pyc")} | TOOL_FILES)
    replay = frozenset(p for p in tracked
                       if requires_kernel([p], lambda _: ("", ""))
                       or p.startswith((".github/workflows/", "blueprint/src/chapters/")))
    return sources, tools, replay


class InputManifest(EngineManifest):
    @classmethod
    def capture(cls, root, *, policy=gir_policy):
        return super().capture(root, policy=policy)
