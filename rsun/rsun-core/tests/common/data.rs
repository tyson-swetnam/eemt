// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! Paths of the data the tests read: files tracked in the repository, and the Gordon Gulch
//! DEM, which is not committed and is located through `RSUN_GORDON_GULCH_DEM`.

#![allow(dead_code)]

use std::path::PathBuf;

/// Environment variable naming a local copy of the Gordon Gulch DEM
/// (`gordongulch_dem_10m_3dep_cog.tif`, USGS 3DEP, U.S. public domain).
pub const GORDON_GULCH_ENV: &str = "RSUN_GORDON_GULCH_DEM";
/// Its size in bytes (the fetch script also checks the SHA-256 below).
pub const GORDON_GULCH_BYTES: u64 = 432_157;
/// SHA-256 of the DEM, as published on the CyVerse data store.
pub const GORDON_GULCH_SHA256: &str =
    "2a0a5f0b9a3a74550c208a1ecd54e1c3c26993e6c670928f8c5a1c73880644b9";

/// The repository root (rsun-core sits at `rsun/rsun-core`).
pub fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// A file tracked in the repository; panics (test failure, never a skip) when it is missing.
pub fn tracked(rel: &str) -> String {
    let p = repo_root().join(rel);
    assert!(
        p.is_file(),
        "{} is tracked in the repository but missing from this checkout",
        p.display()
    );
    p.to_string_lossy().into_owned()
}

/// The Gordon Gulch DEM, or `None` (with a message on stderr) when `RSUN_GORDON_GULCH_DEM` is
/// unset, so the test can skip. If the variable is set, the file must exist, have the
/// published size and SHA-256: anything else fails the test instead of skipping it.
///
/// Fetch it with `rsun/scripts/fetch_gordon_gulch_dem.sh [DIR]`, which verifies the digest
/// and prints the `export RSUN_GORDON_GULCH_DEM=...` line.
pub fn gordon_gulch_dem() -> Option<String> {
    let Some(path) = std::env::var_os(GORDON_GULCH_ENV) else {
        eprintln!(
            "SKIPPED: {GORDON_GULCH_ENV} is not set (the Gordon Gulch DEM is not in the \
             repository; fetch it with rsun/scripts/fetch_gordon_gulch_dem.sh)"
        );
        return None;
    };
    let p = PathBuf::from(&path);
    let bytes = std::fs::read(&p).unwrap_or_else(|e| {
        panic!(
            "{GORDON_GULCH_ENV}={} cannot be read: {e}",
            p.to_string_lossy()
        )
    });
    assert_eq!(
        bytes.len() as u64,
        GORDON_GULCH_BYTES,
        "{GORDON_GULCH_ENV}={}: unexpected size",
        p.display()
    );
    assert_eq!(
        super::sha256::hex(&bytes),
        GORDON_GULCH_SHA256,
        "{GORDON_GULCH_ENV}={}: SHA-256 differs from the published DEM",
        p.display()
    );
    Some(p.to_string_lossy().into_owned())
}
