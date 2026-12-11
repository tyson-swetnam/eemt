// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! wgpu instances and devices created from many threads at once (opt-in, `RSUN_GPU_TESTS=1`).
//!
//! On the NVIDIA Vulkan driver (535.216.03, Tesla T4) threads that created wgpu instances and
//! devices at the same time hung now and then, spinning at 100 % CPU; 276e18a serialises
//! creation in `GpuContext::try_new` and `GpuContext::list_adapters` with a process-wide
//! lock. This test creates contexts from several threads at once and aborts the test process
//! with a message, instead of hanging the test run, when they do not all finish within the
//! time limit. On the T4s, with the lock removed, 17 of 30 runs crashed (SIGSEGV in the
//! driver) or hung; with it, 40 of 40 passed.

mod support;

use rsun_gpu::context::GpuContext;
use std::sync::mpsc;
use std::time::{Duration, Instant};

const THREADS: usize = 8;
const ROUNDS: usize = 4;
/// Far above the normal run time (a few seconds on a T4 and on Mesa lavapipe).
const LIMIT: Duration = Duration::from_secs(120);

#[test]
fn contexts_created_from_many_threads_at_once_do_not_hang() {
    if !support::enabled() {
        return;
    }
    let (tx, rx) = mpsc::channel();
    let start = std::sync::Arc::new(std::sync::Barrier::new(THREADS));
    for t in 0..THREADS {
        let tx = tx.clone();
        let start = start.clone();
        std::thread::spawn(move || {
            start.wait();
            for round in 0..ROUNDS {
                let listed = GpuContext::list_adapters().len();
                let made = GpuContext::try_new(None).map(|ctx| ctx.adapter_name.clone());
                // The receiver may have given up (time limit); nothing to do then.
                let _ = tx.send((t, round, listed, made));
            }
        });
    }
    drop(tx);

    let deadline = Instant::now() + LIMIT;
    let total = THREADS * ROUNDS;
    for done in 0..total {
        let left = deadline.saturating_duration_since(Instant::now());
        match rx.recv_timeout(left) {
            Ok((t, round, listed, made)) => {
                assert!(listed > 0, "thread {t} round {round}: no adapter listed");
                if let Err(e) = made {
                    panic!("thread {t} round {round}: no context: {e}");
                }
            }
            Err(_) => {
                // A panic would return to the test harness, whose exit can wait on the hung
                // driver threads (seen with the lock removed: killed after 170 s); abort
                // ends the process at once.
                eprintln!(
                    "{done} of {total} context creations ({THREADS} threads x {ROUNDS} \
                     rounds) finished within {LIMIT:?}: concurrent wgpu instance/device \
                     creation hung"
                );
                std::process::abort();
            }
        }
    }
}
