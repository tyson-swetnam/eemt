// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! F-C-464: every raster `rsun compute` writes carries the back end that computed it
//! (`RSUN_BACKEND`) and the rsun version (`RSUN_VERSION`), the monthly sums of
//! `--monthly-sums` included (they used to carry neither, while the daily rasters did).

use rsun_core::io::{read_geotiff, read_metadata_item, write_geotiff};
use rsun_core::types::Grid;
use std::process::Command;

#[test]
fn monthly_sums_carry_the_backend_and_version() {
    let dir = std::env::temp_dir().join(format!("rsun-cli-monthly-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = |n: &str| dir.join(n).to_string_lossy().into_owned();

    // The north-west 12 x 12 cells of sol/examples/mcn_10m.tif (UTM, metres).
    let mcn = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../sol/examples/mcn_10m.tif"
    );
    let (full, geo) = read_geotiff(mcn).expect("sol/examples/mcn_10m.tif");
    let mut dem = Grid::new(12, 12, f32::NAN);
    for r in 0..12 {
        for c in 0..12 {
            dem.set(r, c, full.get(r, c));
        }
    }
    write_geotiff(&p("dem.tif"), &dem, &geo, None).unwrap();

    let out = Command::new(env!("CARGO_BIN_EXE_rsun"))
        .args([
            "compute",
            "--dem",
            &p("dem.tif"),
            "--day",
            "1-31",
            "--step",
            "1",
            "--gpu",
            "cpu",
            "--output-dir",
            &p("out"),
            "--monthly-sums",
        ])
        .output()
        .expect("run rsun");
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(out.status.success(), "rsun compute failed: {stderr}");

    let item = |path: &str, key: &str| {
        read_metadata_item(&p(path), key).unwrap_or_else(|e| panic!("{path}: {e}"))
    };
    let backend = Some("radiation=cpu; horizons=none".to_string());
    let version = Some(env!("CARGO_PKG_VERSION").to_string());
    let rasters = [
        "out/global/daily/total_sun_day_1.tif",
        "out/insol/daily/hours_sun_day_31.tif",
        "out/global/monthly/total_sun_jan_sum.tif",
        "out/insol/monthly/hours_sun_jan_sum.tif",
    ];
    let got: Vec<_> = rasters
        .iter()
        .map(|r| (item(r, "RSUN_BACKEND"), item(r, "RSUN_VERSION")))
        .collect();
    std::fs::remove_dir_all(&dir).ok();
    for (r, (b, v)) in rasters.iter().zip(got) {
        assert_eq!(b, backend, "{r}: RSUN_BACKEND");
        assert_eq!(v, version, "{r}: RSUN_VERSION");
    }
}
