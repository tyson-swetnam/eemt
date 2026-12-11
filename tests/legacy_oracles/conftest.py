# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The files in this directory are frozen legacy code and its harness, not tests.

``eemt_smoke_test.py`` matches pytest's default ``*_test.py`` pattern; none of the
frozen modules may be imported by collection (they rewrite ``sys.path`` and read
absolute paths at import time).
"""

collect_ignore_glob = ["*.py"]
