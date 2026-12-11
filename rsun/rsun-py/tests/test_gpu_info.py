# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
#
# SPDX-License-Identifier: GPL-2.0-or-later
"""rsun.gpu_info() (finding F-C-456).

wgpu reports no memory size for an adapter, only limits. gpu_info() used to publish the
adapter's max_buffer_size limit under the key 'vram_bytes' (u64::MAX, 18446744073709551615,
on a Tesla T4). The key is 'max_buffer_bytes' and holds that limit, in bytes.

Without an adapter (CI) gpu_info() returns an empty list and the per-adapter checks are
vacuous; with RSUN_GPU_TESTS=1 an adapter is required.
"""

from __future__ import annotations

import os
import unittest

import rsun


class GpuInfoTests(unittest.TestCase):
    def test_adapter_entries_name_the_buffer_limit(self) -> None:
        adapters = rsun.gpu_info()
        self.assertIsInstance(adapters, list)
        if os.environ.get("RSUN_GPU_TESTS") == "1":
            self.assertTrue(adapters, "RSUN_GPU_TESTS=1 but no wgpu adapter")
        for a in adapters:
            self.assertEqual(
                set(a), {"name", "backend", "device_type", "max_buffer_bytes"}, a
            )
            self.assertGreater(int(a["max_buffer_bytes"]), 0, a)


if __name__ == "__main__":
    unittest.main()
