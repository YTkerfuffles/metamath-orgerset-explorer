"""Version boundary after strengthening proof and definition checks."""


def compatible_versions(browser, native):
    # Prior versions did not enforce compressed hypothesis scope or include
    # all elimination support. Recompute instead of relabeling old evidence.
    return []
