# EEMT pipeline

`eemt/eemt/run-workflow` is a compatibility entry point; the pipeline is
`eemt-workflow eemt` (package `eemt_workflow`, `src/eemt_workflow/`):

```bash
eemt-workflow eemt --dem DEM.tif --output OUT --start-year 2020 --end-year 2020 \
    [--daymet-dir DIR] [--step-minutes 15] [--linke 1.9] [--albedo 0.2] [--num-threads N]
```

It runs the solar pipeline (see `sol/README.md`; with the 12 Daymet leap-year sums in
`*/monthly_leap/` when the range has a leap year), the topographic wetness index
(`terrain/twi.tif`), Daymet V4 R1 daily files (`daymet/{var}_{year}.nc` for prcp,
tmax, tmin and vp: fetched, or copied from `--daymet-dir`) and one EEMT task per year
and month (`eemt/EEMT_Trad_{mon}_{year}.tif`, `eemt/EEMT_Topo_{mon}_{year}.tif`).
The arithmetic is in `eemt_workflow.drivers.monthly` and `eemt_core`; Makeflow runs
the tasks through `eemt-task`.
