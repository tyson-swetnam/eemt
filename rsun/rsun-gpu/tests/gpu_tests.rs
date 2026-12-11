// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

mod support;

use rsun_gpu::context::GpuContext;

#[test]
fn test_list_adapters() {
    if !support::enabled() {
        return;
    }
    let adapters = GpuContext::list_adapters();
    eprintln!("Found {} GPU adapter(s):", adapters.len());
    for (i, a) in adapters.iter().enumerate() {
        eprintln!(
            "  [{}] {} ({}, {}, max_buffer={}MB)",
            i,
            a.name,
            a.backend,
            a.device_type,
            a.max_buffer_bytes / (1024 * 1024)
        );
        assert!(a.max_buffer_bytes > 0, "[{i}] max_buffer_bytes");
    }
    assert!(!adapters.is_empty(), "Should find at least one GPU adapter");
}

/// F-C-458: the index `rsun info` prints for an adapter (its position in `list_adapters`)
/// selects that adapter in `with_index`. `list_adapters` used to enumerate every wgpu back
/// end and `with_index` only Vulkan/Metal/DX12, so with a GL adapter listed (Mesa llvmpipe
/// through EGL) index 1 named the GL adapter and selected nothing.
#[test]
fn adapter_index_selects_the_listed_adapter() {
    if !support::enabled() {
        return;
    }
    let adapters = GpuContext::list_adapters();
    assert!(!adapters.is_empty(), "no adapter listed");
    for (i, a) in adapters.iter().enumerate() {
        let ctx = GpuContext::try_new(Some(i))
            .unwrap_or_else(|e| panic!("adapter [{i}] {} ({}): {e}", a.name, a.backend));
        assert_eq!(
            (ctx.adapter_name.as_str(), ctx.backend.as_str()),
            (a.name.as_str(), a.backend.as_str()),
            "with_index({i})"
        );
    }
}

/// F-C-450: the default adapter gives a context even when its limits are below the ones
/// rsun-gpu used to require (16 GiB buffers, 1 GiB bindings), e.g. Mesa lavapipe; the
/// device then has the adapter's binding limit.
#[test]
fn test_create_gpu_context() {
    let Some(ctx) = support::gpu() else {
        return;
    };
    eprintln!("GPU context created:");
    eprintln!("  Adapter: {}", ctx.adapter_name);
    eprintln!("  Backend: {}", ctx.backend);
    eprintln!("  Max buffer: {} MB", ctx.max_buffer_bytes / (1024 * 1024));
    // F-C-456: the field is the device's max_buffer_size limit, under that name.
    assert_eq!(ctx.max_buffer_bytes, ctx.device.limits().max_buffer_size);
    // Any adapter will do (the name of a Tesla T4 does not contain "NVIDIA").
    assert!(!ctx.adapter_name.is_empty(), "adapter has no name");
}

#[test]
fn test_simple_compute_shader() {
    // Minimal test: create a compute shader that doubles each element in a buffer.
    // This verifies the full wgpu pipeline works: shader compilation, buffer
    // creation, dispatch, readback.

    let Some(ctx) = support::gpu() else {
        return;
    };

    let shader_source = r#"
        @group(0) @binding(0) var<storage, read> input: array<f32>;
        @group(0) @binding(1) var<storage, read_write> output: array<f32>;

        @compute @workgroup_size(64)
        fn main(@builtin(global_invocation_id) id: vec3<u32>) {
            let i = id.x;
            if i < arrayLength(&input) {
                output[i] = input[i] * 2.0;
            }
        }
    "#;

    let shader_module = ctx
        .device
        .create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("test_double"),
            source: wgpu::ShaderSource::Wgsl(shader_source.into()),
        });

    // Input data
    let input_data: Vec<f32> = (0..256).map(|i| i as f32).collect();
    let input_bytes = bytemuck::cast_slice(&input_data);

    let input_buffer = ctx
        .device
        .create_buffer_init(&wgpu::util::BufferInitDescriptor {
            label: Some("input"),
            contents: input_bytes,
            usage: wgpu::BufferUsages::STORAGE,
        });

    let output_buffer = ctx.device.create_buffer(&wgpu::BufferDescriptor {
        label: Some("output"),
        size: (input_data.len() * 4) as u64,
        usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
        mapped_at_creation: false,
    });

    let staging_buffer = ctx.device.create_buffer(&wgpu::BufferDescriptor {
        label: Some("staging"),
        size: (input_data.len() * 4) as u64,
        usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
        mapped_at_creation: false,
    });

    // Pipeline
    let bind_group_layout = ctx
        .device
        .create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some("test_layout"),
            entries: &[
                wgpu::BindGroupLayoutEntry {
                    binding: 0,
                    visibility: wgpu::ShaderStages::COMPUTE,
                    ty: wgpu::BindingType::Buffer {
                        ty: wgpu::BufferBindingType::Storage { read_only: true },
                        has_dynamic_offset: false,
                        min_binding_size: None,
                    },
                    count: None,
                },
                wgpu::BindGroupLayoutEntry {
                    binding: 1,
                    visibility: wgpu::ShaderStages::COMPUTE,
                    ty: wgpu::BindingType::Buffer {
                        ty: wgpu::BufferBindingType::Storage { read_only: false },
                        has_dynamic_offset: false,
                        min_binding_size: None,
                    },
                    count: None,
                },
            ],
        });

    let pipeline_layout = ctx
        .device
        .create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
            label: Some("test_pipeline_layout"),
            bind_group_layouts: &[&bind_group_layout],
            push_constant_ranges: &[],
        });

    let pipeline = ctx
        .device
        .create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: Some("test_pipeline"),
            layout: Some(&pipeline_layout),
            module: &shader_module,
            entry_point: Some("main"),
            compilation_options: Default::default(),
            cache: None,
        });

    let bind_group = ctx.device.create_bind_group(&wgpu::BindGroupDescriptor {
        label: Some("test_bind_group"),
        layout: &bind_group_layout,
        entries: &[
            wgpu::BindGroupEntry {
                binding: 0,
                resource: input_buffer.as_entire_binding(),
            },
            wgpu::BindGroupEntry {
                binding: 1,
                resource: output_buffer.as_entire_binding(),
            },
        ],
    });

    // Dispatch
    let mut encoder = ctx
        .device
        .create_command_encoder(&wgpu::CommandEncoderDescriptor {
            label: Some("test_encoder"),
        });
    {
        let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
            label: Some("test_pass"),
            timestamp_writes: None,
        });
        pass.set_pipeline(&pipeline);
        pass.set_bind_group(0, &bind_group, &[]);
        pass.dispatch_workgroups((input_data.len() as u32).div_ceil(64), 1, 1);
    }
    encoder.copy_buffer_to_buffer(
        &output_buffer,
        0,
        &staging_buffer,
        0,
        (input_data.len() * 4) as u64,
    );
    ctx.queue.submit(Some(encoder.finish()));

    // Readback
    let buffer_slice = staging_buffer.slice(..);
    let (tx, rx) = std::sync::mpsc::channel();
    buffer_slice.map_async(wgpu::MapMode::Read, move |result| {
        tx.send(result).unwrap();
    });
    ctx.device.poll(wgpu::Maintain::Wait);
    rx.recv().unwrap().expect("Buffer map failed");

    let data = buffer_slice.get_mapped_range();
    let output: &[f32] = bytemuck::cast_slice(&data);

    // Verify: each element should be doubled
    assert_eq!(output.len(), 256);
    for (i, &v) in output.iter().enumerate() {
        let expected = i as f32 * 2.0;
        assert!(
            (v - expected).abs() < 0.001,
            "output[{i}] = {v}, expected {expected}"
        );
    }

    drop(data);
    staging_buffer.unmap();

    eprintln!("Compute shader test PASSED: 256 elements doubled on GPU");
}

use wgpu::util::DeviceExt;
