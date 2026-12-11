# Solar radiation pipeline

`sol/sol/run-workflow` is a compatibility entry point; the pipeline is
`eemt-workflow solar` (package `eemt_workflow`, `src/eemt_workflow/`):

```bash
eemt-workflow solar --dem DEM.tif --output OUT [--step-minutes 15] [--linke L] \
    [--albedo 0.2] [--num-threads N]
```

The DEM stays in its own projected CRS (no reprojection; geographic DEMs are refused).
Makeflow runs one GRASS `r.sun` task per day (days 1-365) and one sum per month, in
`OUT`:

| Path | Contents |
|---|---|
| `global/daily/total_sun_day_{d}.tif` | daily global irradiation on the terrain, with cast shadows [Wh m-2 d-1] |
| `global/daily/hours_sun_day_{d}.tif` | daily insolation time [h] |
| `flat/daily/flat_total_sun_day_{d}.tif` | daily global irradiation of a horizontal, unshaded surface at the same elevation (r.sun `-p`, slope = aspect = 0): the denominator of the solar index S_i (SDR-009) |
| `global/monthly/total_sun_{mon}_sum.tif`, `hours_sun_{mon}_sum.tif` | monthly sums |
| `flat/monthly/flat_total_sun_{mon}_sum.tif` | monthly sums of the flat run |
| `eemt-provenance.json` | code version, parameters and input sha256 of the run |
| `_workflow/` | Makeflow file and log, DEM copy, slope and aspect |

`--step-minutes` is converted once to the decimal hours `r.sun step=` expects. A
directory that already holds results of a different run is refused.
