# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT core: solar equations (see equations/registry.toml).

Day angle and solar declination of the r.sun day number (the ESRA forms r.sun uses,
SDR-020 A); sunrise hour angle, sunrise and sunset times and the astronomical day
length over a horizontal surface, in the clamp form approved in SDR-027 A and
SDR-028 A. Latitude ``phi`` and declination ``delta`` are radians in the astronomical
convention (``phi > 0`` north, ``delta > 0`` in June); the results are invariant under
the GRASS r.sun sign flip (both angles negated), because only ``sin(phi) sin(delta)``
and ``cos(phi) cos(delta)`` enter.

Each function is the Lean kernel of the same name in
``lean4-verification/EEMTKernel/Solar/Geometry.lean`` (namespace ``EEMT.Solar``),
written with the same operations in the same order so that the NumPy result agrees
with the reference vectors in ``equations/refvec/solar.json``.
"""

from __future__ import annotations

from typing import NamedTuple

import numpy as np
from numpy.typing import ArrayLike, NDArray

from eemt_core._arrays import floats, out
from eemt_core._registry import equation

__all__ = [
    "SunriseSunset",
    "day_angle",
    "day_length",
    "declination",
    "sunrise_hour_angle",
    "sunrise_sunset",
]

Float = float | NDArray[np.floating]


class SunriseSunset(NamedTuple):
    """Sunrise and sunset in local solar time, hours (output order of the row)."""

    sunrise_h: Float
    sunset_h: Float


@equation("solar.day_angle")
def day_angle(day_of_year: ArrayLike) -> Float:
    """Day angle ``j' = 2 pi j / 365.25`` [rad] of day number ``j``.

    Args:
        day_of_year: day number ``j`` (r.sun ``day=``, 1..365; the row's domain is the
            real interval [1, 366]). Integers give float64; a float input keeps its
            dtype.

    Returns:
        ``j'`` [rad], in ``(0, 2 pi)`` for ``1 <= j <= 365``.

    Source: Hofierka and Suri 2002, p. 4, Eq. (3) (registry row solar.day_angle;
    r.sun ``raster/r.sun/rsunlib.c:129``, OSGeo/grass@8.5.0). Lean:
    ``EEMT.Solar.dayAngle``.
    """
    (j,) = floats(day_of_year)
    return out(2.0 * np.pi * j / 365.25)


@equation("solar.declination")
def declination(day_angle_rad: ArrayLike) -> Float:
    """Solar declination [rad], astronomical sign (positive in June):
    ``delta = asin(0.3978 sin(j' - 1.4 + 0.0355 sin(j' - 0.0489)))``.

    The r.sun/ESRA form (SDR-020 A). GRASS r.sun uses ``-delta`` internally
    (``com_declin``, raster/r.sun/main.c:2117-2130); this function returns the
    astronomical sign that :func:`day_length` and :func:`sunrise_hour_angle` take.

    Args:
        day_angle_rad: day angle ``j'`` [rad] from :func:`day_angle`.

    Returns:
        ``delta`` [rad], within about +-0.41 rad.

    Source: Hofierka and Suri 2002, p. 5, Eq. (15) (registry row solar.declination;
    attributed there to Gruter 1984). Lean: ``EEMT.Solar.declination``.
    """
    (jp,) = floats(day_angle_rad)
    return out(np.arcsin(0.3978 * np.sin(jp - 1.4 + 0.0355 * np.sin(jp - 0.0489))))


def _clamp_unit(x: Float) -> Float:
    """``clamp(x, -1, 1)`` as the kernel ``clampUnit`` writes it; NaN passes through."""
    return np.where(x < -1.0, -1.0, np.where(1.0 < x, 1.0, x))[()]


@equation("solar.sunrise_hour_angle")
def sunrise_hour_angle(lat_rad: ArrayLike, decl_rad: ArrayLike) -> Float:
    """Sunrise hour angle over a horizontal surface, ``omega_s`` [rad].

    ``omega_s = arccos(clamp(-C33 / C31, -1, 1))`` with ``C33 = sin(phi) sin(delta)``
    and ``C31 = cos(phi) cos(delta)`` (``-C33/C31 = -tan(phi) tan(delta)``). The clamp
    gives ``pi`` in polar day and ``0`` in polar night (SDR-027 A).

    Args:
        lat_rad: latitude ``phi`` [rad], astronomical sign (north positive).
        decl_rad: solar declination ``delta`` [rad], astronomical sign.

    Returns:
        ``omega_s`` in ``[0, pi]`` [rad].

    Domain: ``|cos(phi) cos(delta)| >= 1e-4`` (SDR-027 A). Outside it the quotient is
    not meaningful and is evaluated as IEEE arithmetic gives it (no guard: the Lean
    kernel has none).

    Source: Hofierka & Suri 2002, p. 5, Eq. (19); FAO-56 ch. 3 Eq. 25 (clamp form,
    SDR-027 A). Lean: ``EEMT.Solar.sunriseHourAngle``.
    """
    phi = np.asarray(lat_rad)[()]
    delta = np.asarray(decl_rad)[()]
    c33 = np.sin(phi) * np.sin(delta)
    c31 = np.cos(phi) * np.cos(delta)
    return np.arccos(_clamp_unit(-(c33 / c31)))


@equation("solar.sunrise_sunset_times")
def sunrise_sunset(lat_rad: ArrayLike, decl_rad: ArrayLike) -> SunriseSunset:
    """Sunrise and sunset in local solar time [h], with the polar branches.

    ``t_r = 12 - (12/pi) omega_s`` and ``t_s = 12 + (12/pi) omega_s`` with ``omega_s``
    from :func:`sunrise_hour_angle`; polar day gives ``(0, 24)``, polar night
    ``(12, 12)`` (SDR-027 A). Geometric sunrise: centre of the disc on the mathematical
    horizon, no refraction.

    Args:
        lat_rad: latitude [rad], astronomical sign.
        decl_rad: solar declination [rad], astronomical sign.

    Returns:
        ``SunriseSunset(sunrise_h, sunset_h)``, hours of local solar time.

    Source: OSGeo/grass@8.5.0 raster/r.sun/rsunlib.c:153-175 (normal branch) with the
    clamp form of SDR-027 A. Lean: ``EEMT.Solar.sunriseSunset``.
    """
    ws = sunrise_hour_angle(lat_rad, decl_rad)
    half = 12.0 / np.pi * ws
    return SunriseSunset(12.0 - half, 12.0 + half)


@equation("solar.day_length")
def day_length(lat_rad: ArrayLike, decl_rad: ArrayLike) -> Float:
    """Astronomical day length ``N = (24/pi) omega_s`` [h] (clamp form, SDR-028 A).

    This is the daylight-hours input ``H`` of the Hamon PET (SDR-028 A), not r.sun's
    ``insol_time``.

    Args:
        lat_rad: latitude [rad], astronomical sign.
        decl_rad: solar declination [rad], astronomical sign.

    Returns:
        ``N`` in ``[0, 24]`` [h].

    Source: FAO-56 ch. 3, Eq. (34). Lean: ``EEMT.Solar.dayLength``.
    """
    return 24.0 / np.pi * sunrise_hour_angle(lat_rad, decl_rad)
