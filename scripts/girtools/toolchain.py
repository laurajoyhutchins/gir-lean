"""Resolve official Lean release artifacts from the toolchain pin and checksum lock."""
import argparse
from dataclasses import asdict, dataclass
import os
from pathlib import Path
import re
import tomllib
from .metadata import cache_prefix

ROOT = Path(__file__).resolve().parents[2]
LOCK_NAME = "lean-release-lock.toml"
TAG = r"v[0-9]+\.[0-9]+\.[0-9]+"
PLATFORMS = {"Linux-X64": "linux"}


@dataclass(frozen=True)
class Release:
    tag: str
    platform: str
    archive: str
    directory: str
    url: str
    sha256: str


def resolve(toolchain, lock, platform):
    """No network resolution, arbitrary URL, or unpinned version fallback."""
    match = re.fullmatch(r"leanprover/lean4:(" + TAG + r")", toolchain.strip())
    if match is None:
        raise ValueError("expected an exact stable leanprover/lean4 release pin")
    tag = match.group(1)
    if platform not in PLATFORMS:
        raise ValueError(f"unsupported Lean release platform: {platform}")
    if set(lock) != {"releases"} or not isinstance(lock["releases"], dict):
        raise ValueError("invalid Lean release lock")
    for version, platforms in lock["releases"].items():
        if not re.fullmatch(TAG, version) or not isinstance(platforms, dict) or not platforms:
            raise ValueError("invalid release tag or platform table")
        for name, entry in platforms.items():
            if (name not in PLATFORMS or not isinstance(entry, dict)
                    or set(entry) != {"sha256"} or not isinstance(entry["sha256"], str)
                    or not re.fullmatch(r"[0-9a-f]{64}", entry["sha256"])):
                raise ValueError(f"invalid checksum pin: {version}/{name}")
    try:
        checksum = lock["releases"][tag][platform]["sha256"]
    except KeyError as exc:
        raise ValueError(f"no pinned checksum for {tag}/{platform}") from exc
    directory = f"lean-{tag[1:]}-{PLATFORMS[platform]}"
    archive = directory + ".tar.zst"
    url = f"https://github.com/leanprover/lean4/releases/download/{tag}/{archive}"
    return Release(tag, platform, archive, directory, url, checksum)


def load(platform, root=ROOT):
    root = Path(root)
    with (root / LOCK_NAME).open("rb") as stream:
        return resolve((root / "lean-toolchain").read_text(encoding="utf-8"),
                       tomllib.load(stream), platform)


def check_version(release, output):
    expected = release.tag[1:]
    match = re.match(r"Lean \(version ([^,\s)]+)[,)]", output.strip())
    if match is None or match.group(1) != expected:
        raise ValueError(f"installed Lean version does not match {release.tag}: {output!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--platform", required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--github-output", action="store_true")
    mode.add_argument("--check-version")
    args = parser.parse_args()
    release = load(args.platform)
    if args.github_output:
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as stream:
            outputs = asdict(release)
            outputs['cache_key'] = cache_prefix('release', outputs).removesuffix('-')
            for key, value in outputs.items():
                stream.write(f"{key}={value}\n")
    else:
        check_version(release, args.check_version)


if __name__ == "__main__":
    main()
