# GoPro MAX & HERO/Mission 1 Mapillary and Google Street View Workflow Tool

GoPro Workflow is a Windows desktop application, written in Python, that processes footage from the **GoPro MAX 1**, **GoPro MAX 2**, **GoPro HERO series**, and **GoPro Mission 1 series** for use with **Mapillary** and **Google Street View**.

It automates video preparation, GPMF metadata extraction and muxing, GPX generation, GPS validation and recovery, gap, tunnel and drift handling, optional Nadir processing, time-based frame sampling, and Mapillary processing and upload. It also prepares Street View MP4/GPX pairs and can upload them to Google Street View and track their status.

> [!IMPORTANT]
> Always use the latest release. GoPro Workflow includes an automatic version checker. Development and beta builds may contain fixes that older public releases do not have.

## Support the project

If GoPro Workflow saves you time and you would like to support its development:

[☕ Buy me a coffee via PayPal](https://www.paypal.com/paypalme/mfaken)

## Privacy and Google authorization

- [GoPro Workflow homepage](https://gopro-workflow.faken.eu/)
- [Privacy Policy](https://gopro-workflow.faken.eu/privacy.html)

Google authorization is optional. It is used only to upload to Google Street View and to retrieve upload status. Sign-in takes place in the normal system browser, and GoPro Workflow never receives or stores your Google password.

The distributed Windows application uses a bundled production Desktop OAuth client. A local authorization token is stored so that a valid session can be restored without opening the browser at every startup. To remove access, use **Sign out** in GoPro Workflow or revoke access in your Google Account security settings.

The OAuth application is intended for a limited group of known users and has not been independently verified by Google. Google may therefore show an **unverified app** warning the first time you authorize it.

### OpenStreetMap requests

To fill GPS gaps and check for drifting GPS, GoPro Workflow downloads road data from a public OpenStreetMap (Overpass) server. The map tiles along the **whole route** of each recording are requested, so the area you recorded in is sent to that server. Nothing else is sent. The tiles are kept on your computer in the folder `osm_maps`, whose file names show the areas you recorded in. The related options can be switched off under **Configuration > GPS Settings** (see [GPS gaps, tunnels, and drifting GPS](#gps-gaps-tunnels-and-drifting-gps)).

## Core principles

- GoPro Workflow maintains one central, validated authority for GPS and timestamps.
- Mapillary and Google Street View use the same validated route and timeline.
- Neither Mapillary nor Google Street View is authoritative for the other.
- GPS recovery is fail-safe and auditable.
- Original GPS positions and timestamps are never invented. The only exceptions are the filling of detected GPS gaps along the mapped road and the correction of confirmed GPS drift. They are explicitly marked, logged, shown in the GPS review and kept to a minimum (see [GPS gaps, tunnels, and drifting GPS](#gps-gaps-tunnels-and-drifting-gps)).
- Unsafe outputs are blocked instead of being silently accepted.

## Features

### Graphical user interface

- A Windows GUI built with Tkinter.
- Separate workflows for GoPro MAX footage and for HERO/Mission 1 footage.
- Configuration for source and target locations, video quality, GPU encoding, Nadir processing, GPS review, Mapillary, and Google Street View.
- Standard and Extended Output Logs, including TXT and XML output.
- Detailed per-file workflow monitoring, with phase messages in each file's information bar.
- Per-phase progress, queue, and upload tracking.
- A GPS route preview and an expandable GPS Vector Editor.
- Clear final summaries of accepted, rejected, deferred, and failed items.
- Persistent JSON settings with safe migration.
- An early startup splash while the packaged one-file executable starts up.

### Current bundled toolchain

The packaged release is built around:

- **FFmpeg 9.1** with matching FFprobe as the automatic default.
- Manual selections for FFmpeg 9.0.1, 8.1.2, and 8.1.1.
- An automatic fallback to FFmpeg 8.1.1 for NVENC compatibility with older NVIDIA drivers, where applicable.
- **ExifTool 13.71**, with a minimum required runtime version of 13.64.
- **Mapillary Tools 0.15.2** as the leading runtime. **Automatic** selects the newest versioned executable in `tools`; older bundled versions can be selected manually.
- Portable ImageMagick for the restricted PNG-only Nadir workflow.

A manually selected FFmpeg or Mapillary Tools version stays active until **Automatic** is selected again.

## GoPro MAX 360-degree workflow

### Camera support

- GoPro MAX 1, including the 2019 and 2025 models.
- GoPro MAX 2.

### Video-mode support

- Standard video.
- TimeWarp 2X.
- TimeWarp 5X.
- Automatic detection of the MAX model and recording mode.

Other TimeWarp factors are intentionally rejected because they have not been validated for the complete Mapillary and Street View workflow.

### Supported stitched video formats

- GoPro CineForm.
- HEVC/H.265.
- H.264.

### Automated preparation

- Matching of original `.360` files with stitched `.mp4` or `.mov` exports.
- GPMF stream detection and extraction.
- Compatibility with the legacy MAX 2 GPMF stream.
- GPMF metadata muxing into prepared media.
- Metadata transfer from the original `.360` file.
- Video stream validation with FFprobe.
- 8-bit and 10-bit handling.
- Preservation of equirectangular projection metadata where supported.
- Codec-aware heavy-processing capacity for CineForm and HEVC.
- Checkpoints and recovery of incomplete runs (MAX workflow only).

## Essential GoPro Player export settings

For MAX footage, export a stitched equirectangular video at the highest available resolution.

Recommended settings:

- Use **Batch Exporter** where appropriate.
- Enable **Horizon Level**.
- Keep **Direction Lock** and **Horizon Lock** enabled for all supported use cases, including walking, cycling, and driving, for both Mapillary and Google Street View.
- Select HEVC for compact output, or CineForm when maximum intermediate quality is required.
- Use the highest available export quality.

The original `.360` recording and the stitched video must have the same base name.

Example:

```text
GS010123.360
GS010123.mp4
```

or:

```text
GS010123.360
GS010123.mov
```

## Early GPS preflight

GPS is checked as soon as the GPMF stream is available, before any expensive video processing begins.

The preflight can detect:

- Missing GPS data.
- Missing, empty, or invalid timestamps.
- Duplicate timestamps.
- Timestamps that locally go backward or are non-monotonic.
- Invalid coordinates.
- Startup points without a valid fix.
- Unrealistic speed discontinuities.
- Isolated GPS jumps.
- Displaced GPS clusters.
- Gaps in GPS continuity, including suspected tunnels and short outages under a viaduct.
- GPS that drifts while the camera still reports a good fix.
- Routes that wind around one spot, such as the stairs of a tower.
- Too few timed anchors.
- Inconsistencies in the TimeWarp timeline.

GPS5 sample timing is reconstructed from the GPMF stream so that coordinates match the video timeline. For TimeWarp, speed and profile checks are based on the real GPS time, not on the compressed video timeline.

When a route cannot be recovered safely and no other enabled output needs it, GoPro Workflow skips unnecessary heavy processing such as Nadir encoding, muxing, metadata transfer, GPX generation, and Street View timestamp correction.

## GPS normalization and recovery

The GPS engine works with the original coordinates and timestamps from the GoPro telemetry.

Supported operations:

- Removing coordinate samples without usable timestamps.
- Excluding invalid startup points, such as `fix=0`, an invalid DOP, or `0,0` coordinates.
- Recovering duplicate timestamps. A single removed duplicate timestamp is treated as normalization, not as a GPS particularity.
- Removing a limited number of locally backward timestamps.
- Correcting isolated speed jumps.
- Recovering short sequences of displaced points.
- Iterative recovery of multi-point clusters.
- Trimming GPS drift at the start or end of a route caused by standing still, for example under a roof or canopy.
- Removing a final GPS tail when it can be safely identified as faulty.
- Running a complete validation after every accepted correction.

After every accepted correction, the active route is rebuilt, and all distances, speeds, courses, and acceleration transitions are recalculated.

The GPS Vector Editor shows automatic corrections, such as trims and filled gaps, as an orange dashed line with the original GPS, so the user can see why a route was changed.

## Iterative GPS recovery

Difficult routes are processed iteratively:

1. Detect the worst remaining discontinuity.
2. Test multiple point-removal windows.
3. Evaluate each possible replacement bridge.
4. Apply only a safe candidate.
5. Rebuild the complete active route.
6. Recalculate geometry and speed statistics.
7. Search for the next discontinuity.
8. Repeat until the route is stable or no safe recovery remains.
9. Run a complete post-recovery validation.

### Recovery limits

- A maximum of 12 points per local candidate.
- A maximum of 30 removed timed points per complete route.
- A maximum of 10 recovery rounds.
- A maximum bridge duration of 10 seconds.
- No coordinate interpolation outside the explicitly marked gap filling described below.
- No timestamp interpolation, except that untimed GPS5 samples get evenly spaced times inside their GPS second.
- No point reordering.
- A complete validation of the final route.

If no safe recovery is possible, the item is rejected with a machine-readable reason. Its source files stay where they are. Moving them to a run-specific `Needs_Review` folder is optional (`MoveProblemFilesToNeedsReview` in `GoPro_Workflow.json`).

## GPS gaps, tunnels, and drifting GPS

Three options under **Configuration > GPS Settings**, all enabled by default, control how GPS outages and drift are handled. They need **GPS route review** and the `<fix>` and `<pdop>` lines in `tools/gpx.fmt`.

- **Fill GPS gaps automatically (tunnels, viaducts) along OpenStreetMap roads**
  - Every GPX is first checked locally for gaps without a GPS fix. Recordings without a gap are not changed.
  - A short gap (about 0.8 to 5 seconds, for example under a viaduct) gets a smooth line between the good GPS before and after it. That needs no review and is shown in Adjust GPS as an orange dashed line.
  - A longer gap (a tunnel) is filled along the mapped OpenStreetMap road, using the camera motion sensors (braking, traffic jams, stops, exits). Such a route must be approved in the GPS review.
  - This also covers long bicycle tunnels, roadworks and reversible lanes, GPS that needs some seconds to settle after a tunnel, and a parking garage at the end of a recording.
  - When in doubt nothing is changed. The reason is logged and shown in Adjust GPS.
  - Filling only moves coordinates. When GPS times or the number of timed points would change, the fill is undone for that file, so the route stays valid for Street View.
- **Correct drifting GPS with map and gyroscope**
  - The motion sensors of every recording are compared with the GPS. Between tall buildings or under a wide viaduct the GPS can drift while the camera reports a good fix.
  - A drifting stretch is only put on the road when map and gyroscope both confirm it. Otherwise it is left unchanged and reported with its position in the video.
  - Uncorrected drift of 15 m or more is an attention point: the file gets an orange card and does not continue automatically. Smaller drift is only a remark.
  - The check is skipped when sensors and GPS do not agree, for example with a loose or hand-held camera.
- **Keep the OpenStreetMap roads on disk**
  - Roads are kept in tiles of about 2.5 × 2.5 km in the folder `osm_maps` under the temporary working location, or in `%LOCALAPPDATA%\GoProMapillaryWorkflow`.
  - Tiles along the whole route are collected from all recordings and requested together from the public Overpass server, with pauses between requests. Tiles older than 7 days are refreshed in the background, and when that fails the tile on disk stays in use. Tiles are never deleted automatically.
  - With this option off, roads are only kept in memory while the program is open.

Gaps and drift are handled by modules contributed by Otto.

## Movement-profile detection

Routes are classified automatically using robust speed distributions and route characteristics, rather than a single maximum-speed value.

Profiles:

- `walking`
- `cycling`
- `urban_fast`
- `driving`

The analysis includes the average, median, P75, P90, and P95 speeds, the proportion of faster segments, local medians, and route geometry.

### Dynamic correction limits

| Profile | Dynamic correction range |
| --- | ---: |
| Walking | Conservative, normally around 30 km/h |
| Cycling | 65–90 km/h |
| Urban fast | 80–120 km/h |
| Driving | 150–250 km/h |

A point is never removed only because its calculated speed exceeds the active limit. The surrounding geometry, course, distance, duration, and replacement bridge are also evaluated.

### Advanced checks

- Bridge distance and duration.
- Bridge speed.
- Local median speed.
- Incoming and outgoing speeds.
- Incoming and outgoing course.
- Course change across the bridge.
- Acceleration around the transition.
- Distance to the expected route corridor.
- Issues remaining after the route is rebuilt.
- Analysis of compact routes and intentional turnarounds. Every turnaround is judged separately, so a route with several U-turns is not blocked as a whole.
- Detection of routes that wind around one spot. They are useless for Mapillary and Street View: a doubtful route needs review, a clear one (for example the stairs of a tower) is rejected and never sampled, processed, or uploaded.

## GPS review

Routes that need user review can be opened in the GPS Vector Editor. Available map layers include streets, cycling, and satellite imagery.

The review workflow supports:

- Route inspection at detailed zoom levels.
- Display of automatic corrections, trims, filled gaps, and the reason a gap or drift was not corrected.
- Safe removal of selected points. The editor refuses to save when removed points leave a long straight connection without any GPS.
- Revalidation after edits, with the same verdicts as the final check, including the winding-route check.
- **Route is correct**: releases the route unchanged, without moving or deleting points. The decision is logged. A clear winding route asks for confirmation first.
- Accepting legitimate speed warnings without deleting route points.
- **Reject file**: takes effect when **CONTINUE** is pressed. Until then it can be undone in Adjust GPS.
- Audit logging of all decisions.

### GPS review behavior

You can configure how the workflow continues while routes are under review:

- **Wait for all routes** (default): processing continues only after every route has been reviewed.
- **Continue with approved routes**: approved items continue immediately, while items that need review are set aside and wait.

Combined with **Automatically continue GPS review after 10 seconds when routes have no particularities**, routes without particularities continue on their own and routes that need a check are set aside.

Items that are set aside are never sampled, processed, or uploaded until they are explicitly accepted. Their monitor bar turns completely red, and the text below the bar explains why. Their source files stay where they are.

A successful final validation replaces a provisional early-review state. Downstream processing stays blocked until a route is definitively accepted or rejected.

## Mapillary integration

- Mapillary Tools 0.15.2 is the leading runtime. Older bundled versions can be selected manually.
- The workflow runs its own central GPX and timestamp validation before Mapillary processing.
- Supported actions:
  - Sample, Process, and Upload.
  - Sample and Process Only.
  - Upload Only.
- Dynamic FIFO queues for sampling and upload.
- Mapillary uploads do not use heavy sampling capacity.
- Existing upload history and content that has already been uploaded are classified separately from failures.
- Mapillary output is parsed independently of timestamped log prefixes.
- Upload success, duplicates, processing status, and cleanup status are kept as separate data.

### Time-based sampling

Every recording (MAX and HERO/Mission 1) is sampled by time instead of by distance:

1. The sampling interval follows from the top speed of the validated GPS route.
2. `mapillary_tools` extracts the images from the whole video. It no longer decides from its own reading of the GPS which part of the video is used.
3. GoPro Workflow writes the validated route into the images and thins out the extra images of slow driving or standing still, so the configured sample distance still applies.

This needs more time and temporary disk space than distance sampling. A recording without usable GPS at the start falls back to distance sampling. Setting `MapillarySamplingMode` to `distance` in `GoPro_Workflow.json` restores distance sampling for all recordings.

### Sample-range protection

Before a full-route GPS override is applied, the workflow compares the time range of the Mapillary samples with the video duration.

If more than 5 seconds and more than 1% of the video is missing at the start or at the end, the item is blocked instead of being stretched over the complete GPX route. A blocked item is never marked as OK, never gets a GPX override, and is never queued for processing or upload. Long gaps between time-sampled images are reported as well.

Distributed authority anchors are checked at approximately:

```text
0%, 10%, 25%, 50%, 75%, 90%, 100%
```

### Images rejected by Mapillary

When `mapillary_tools process` rejects only a few images with a zig-zag error (at most 1% of the images, and not more than 3 in a row), those images stay out of the upload and the rest continues. In every other case the item is set aside.

## Google Street View preparation

- GPX generation from validated GoPro telemetry.
- Creation of compatible MP4/GPX pairs in `SVS_Prepared_Files`.
- Synchronization of the QuickTime header with the first valid GPX timestamp.
- Validation of critical QuickTime date fields.
- Separate routes for MAX 1 Standard, MAX 2 Standard, and supported TimeWarp footage.
- Optional removal of audio from the prepared Street View video.
- Fail-safe rejection when a valid pair cannot be produced.

### MAX 1 with a corrected route

A standard MAX 1 video whose route was corrected in Adjust GPS (or by a reviewed gap fill) is delivered only as a Street View pair: the video without GPMF and audio, together with the corrected GPX. The separate MAX 1 MP4 copy with the original GPS route is not made for it. Without corrections, the existing MAX 1 route (MP4 copy with GPMF) is unchanged.

### Synchronized QuickTime fields

- Create Date.
- Modify Date.
- Track Create Date.
- Track Modify Date.
- Media Create Date.
- Media Modify Date.

## Google Street View upload

Google Street View upload is optional. Internally, it uses the Google Street View Publish API.

- A bundled production Desktop OAuth client.
- Sign-in through the normal system browser.
- PKCE, state validation, and a localhost callback.
- GoPro Workflow never receives or stores your Google password.
- Silent restoration of the refresh token at startup.
- Interactive sign-in only after the user selects **Sign in with Google**.
- Color-coded authorization status in Configuration and Street View Uploads.
- Exactly one active Street View upload at a time.
- A safe serial FIFO upload queue.
- Local tracking of operation and PhotoSequence identifiers.
- Direct links to the exact sequence in Street View Studio.
- Manual linking of existing Street View Studio uploads.
- Status-aware archive and recovery actions.
- Explicit sign-out and removal of local credentials.

### Google processing status

- For the first 60 days, a Google record that is not yet final stays in the normal **Processing** view.
- From day 60, a record that is still not final moves to the **> 60 days** view.
- Explicit Google failures appear immediately in **Errors / Attention**.
- Temporary failures when checking status can be retried and are not immediately treated as upload failures.
- Completed records and definitively failed records are not refreshed unnecessarily.

## Optional Nadir processing

The optional Nadir feature hides the camera mount, tripod, or vehicle roof, either with a bundled or custom PNG patch or by blurring the original Nadir area.

Features:

- Restricted PNG-only ImageMagick processing.
- A **Blur original Nadir area** mode with adjustable strength (Low, Medium, Strong).
- Automatic patch scaling.
- Equirectangular 360-degree support.
- Patch caching.
- Adaptive parallel encoding.
- Hardware encoder testing.
- 8-bit and 10-bit video handling.
- Preservation of equirectangular projection metadata.
- Codec-aware capacity, including one heavy CineForm task at a time.
- Waits for available memory before starting heavy tasks, with a flashing taskbar button.

## GPU encoding

Available acceleration options depend on the installed hardware and the bundled FFmpeg build:

- NVIDIA NVENC.
- Intel Quick Sync Video.
- AMD AMF.
- Software `libx265` fallback where appropriate.

Automatic mode uses FFmpeg 9.1. FFmpeg 8.1.1 remains available as an automatic NVENC compatibility fallback for older NVIDIA drivers.

## GoPro HERO and Mission 1 workflow

- Dedicated processing for standard MP4/MOV footage.
- GoPro Mission 1 support through the HERO workflow.
- Internal GPMF handling.
- Configurable frame-sampling distance.
- Time-based frame extraction with `mapillary_tools`.
- GPS validation, gap filling, drift handling, and review.
- Mapillary processing and optional upload.
- The same monitoring, result store, cleanup, and reporting architecture as the MAX workflow, where technically applicable.

Run resume is intentionally available only for the MAX workflow. Normal Pause/Continue during an active run is a separate feature.

## Workflow monitoring and final reporting

- Stable per-item identities across all phases.
- A central, thread-safe run result store.
- Separate GPS, Mapillary, Street View, upload, and cleanup results.
- Route distance is stored once per item and reused without a final GPX rescan.
- Dynamic waiting queues that exclude active tasks.
- Clear status separation between working, waiting, and waiting for review.
- A rejected route is shown as rejected, not as a failure of a later phase.
- Responsive GUI updates with coalesced progress output.
- Problem files are retained in place. Moving them to `Needs_Review` is optional.
- Verified cleanup with source and destination checks. After a successful run the workflow also removes its own route copies, manifests, and correction overlays. An edited route (`_manual_edited.gpx`) is only removed when an identical copy is archived or archiving is off. Items in review, set aside, blocked, or not completed keep everything.
- Results are frozen before final reporting.
- No expensive final ffprobe, GPX, or JPEG rescan during normal reporting.
- Synchronized completion of the TXT and XML logs.

## Requirements

The recommended option is the compiled Windows `.exe` release. The required command-line utilities and portable dependencies are included in the packaged release.

### Running from Python source

To run from source, you need:

1. Python 3.x.
2. FFmpeg and FFprobe.
3. ExifTool 13.64 or newer, including `tools/gpx.fmt` with the `<fix>` and `<pdop>` lines.
4. Mapillary Tools (0.15.2 recommended).
5. ImageMagick, or the packaged portable ImageMagick directory.
6. The required Python dependencies, such as Pillow, tkintermapview, and pywebview where used.
7. A valid `resources/google_oauth_desktop.json` if you are building a distribution with Google Street View upload.

The application expects bundled runtimes under `tools/`. Runtime locations are not intended to be configured by normal end users.

> [!CAUTION]
> Never commit `credentials/svs_oauth_token.json`, OAuth client secrets, or other credentials to version control.

## Basic configuration

1. Select the source and target directories.
2. Select **Automatic (FFmpeg 9.1)** unless you need a specific compatibility version.
3. If you want to upload to Mapillary, select or authenticate the local Mapillary profile.
4. Configure the Mapillary sample distance and upload workers.
5. Under **GPS Settings**, enable GPS route review, choose the review behavior (**Wait for all routes** or **Continue with approved routes**), and check the three gap, drift, and map options.
6. If you want to upload to Street View, sign in with Google under **Google Street View upload**.
7. Select the MAX or the HERO/Mission 1 workflow.
8. Choose the processing and upload actions you need.
9. Configure quality, GPU, and optional Nadir settings.
10. Start the workflow.
11. Review the GPS decisions, and check the monitor status and final summaries.

## Important notes

> [!WARNING]
> Standard VLC cannot replace GoPro Player for converting proprietary GoPro MAX `.360` footage into a correctly stitched equirectangular video.

- Keep each `.360` file and its stitched video under the same base name.
- GPS recovery is intentionally fail-safe.
- Apart from marked gap filling and confirmed drift correction, no synthetic GPS positions or timestamps are generated.
- A successful GPS correction does not replace the final MP4/GPX synchronization checks.
- Google Street View and Mapillary uploads are separate actions with separate statuses.
- Always review the GPS preflight, recovery, correction, and final result summaries.

## Logging and troubleshooting

The workflow creates standard and Extended Output Logs. Extended logs are available as TXT and XML.

When reporting an issue, include:

- The application version and build ID.
- The camera model and recording mode.
- The source codec.
- The workflow phases you enabled.
- The relevant final summary tables.
- The GPX rejection code, if applicable.
- Approximately 30 to 50 lines around the first warning or error.

Do not include OAuth tokens or other credentials. Report security issues privately as described in [SECURITY.md](SECURITY.md).

Useful prefixes include:

```text
[GPS PREFLIGHT]
[GPS PREFLIGHT OK]
[GPS PREFLIGHT REJECTED]
[GPS ITERATIVE FIX]
[GPS ROUTING]
[GPS FIX]
[GPS REVIEW]
[GPS SUMMARY]
[GPS TUNNEL CHECK]
[GPS TUNNEL SUSPECTED]
[GPS TUNNEL NOT FILLED]
[GPS DRIFT]
[GPS COIL REJECTED]
[OSM CACHE]
[OSM FETCH]
[MAPILLARY TIME SAMPLING]
[MAPILLARY SAMPLE COVERAGE]
[MAPILLARY GPS AUTHORITY]
[SVS API]
[FINAL CLEANUP COMPLETE]
[RUN RESULTS FINALIZED]
[FINAL REPORT GENERATION START]
[FINAL REPORT GENERATION COMPLETE]
```

## Development history

See [CHANGELOG.md](CHANGELOG.md) for detailed release notes.

### Version 6.8.2

- Every recording is sampled by time and gets the validated route, with a fallback to distance sampling.
- Short GPS gaps, tunnels, and drifting GPS are handled with OpenStreetMap and the camera motion sensors, including bicycle tunnels and roadworks.
- OpenStreetMap roads are kept on disk in tiles and requested together, with pauses between requests.
- Added **Route is correct** to the GPS review, a Reject that can be undone until CONTINUE, and detection of routes that wind around one spot.
- A MAX 1 video with a corrected route is delivered as a Street View pair.
- Workflow files are cleaned up after a successful run, and problem files stay where they are.
- Improved the final report and the Workflow Monitor.

### Version 6.8.1

- Added automatic tunnel detection with OSM-based gap filling, enabled by default.
- Added a configurable GPS review behavior: wait for all routes (default) or continue with approved routes while flagged items wait.
- Trimming of stationary GPS drift at the start and end of a route, made visible in the GPS Vector Editor.
- A truncated Mapillary sample range now blocks the item completely.
- Adopted Mapillary Tools 0.15.2 and ExifTool 13.71.
- Improved Workflow Monitor status: phase messages in the per-file information bars, a clear difference between working and waiting, and fully red bars for deferred items.
- Notification when the workflow is waiting for available memory.

### Version 6.7 development line

- Adopted FFmpeg 9.1 as the automatic default.
- Added a bundled production Google Desktop OAuth client.
- Added optional Google Street View upload and status management.
- Added serial dispatching of Street View uploads.
- Added sample-range protection before the Mapillary GPS override.
- Expanded distributed GPS authority verification.
- Added Nadir blur mode and checkpoint/run recovery for MAX.
- Added route distance and final reporting based on the central result store.
- Improved startup splash behavior for packaged one-file builds.
- Changed the Google "likely stuck" threshold to 60 days.

### 28 July 2026: Version 5.7.0

- Added iterative GPS track recovery.
- Added a complete route rebuild after each accepted correction.
- Added multi-point cluster recovery.
- Added course, acceleration, bridge-speed, and route-corridor checks.
- Added dynamic cycling limits and the `urban_fast` profile.
- Added structured GPS preflight and recovery summaries.

### 1 June 2026: Mission 1 support

- Added GoPro Mission 1 support through the standard HERO workflow.

### 20 April 2026: Version 5.2.0

- Added supported TimeWarp processing for GoPro MAX 1 and MAX 2.

### 15 December 2025: Version 4.2.2

- Added GPU-accelerated encoding for Nadir-processed video.

## Third-party tools and services

GoPro Workflow bundles or uses the third-party tools and services below. Each one remains the property of its authors and is covered by its own license. The GoPro Workflow license does **not** apply to these components.

### Bundled tools (`tools/`)

| Tool | Purpose | License | Source |
|---|---|---|---|
| **FFmpeg / FFprobe** | Video decoding, encoding, Nadir treatment, and metadata inspection | LGPL-2.1-or-later or GPL-2.0-or-later, depending on the build configuration | [ffmpeg.org](https://ffmpeg.org) |
| **ExifTool** (Phil Harvey) | GPMF/GPS extraction, GPX generation (`gpx.fmt`), and image metadata | The same terms as Perl (Artistic License or GPL) | [exiftool.org](https://exiftool.org) |
| **mapillary_tools** | Video sampling, geotagging, and upload to Mapillary | BSD-2-Clause | [github.com/mapillary/mapillary_tools](https://github.com/mapillary/mapillary_tools) |
| **ImageMagick** (portable) | PNG-only Nadir patch preparation | ImageMagick License | [imagemagick.org](https://imagemagick.org) |

These tools are distributed unmodified as prebuilt binaries. Their source code is available from the projects linked above. If the bundled FFmpeg build is GPL-licensed, the GPL terms apply to that binary.

### Online services and data

- **Mapillary**: image uploads are subject to the Mapillary Terms of Use.
- **Google Street View Publish API**: uploads are subject to the Google APIs Terms of Service and the Street View policies.
- **OpenStreetMap**: map display, gap filling, and drift correction use OpenStreetMap data. © OpenStreetMap contributors, available under the Open Database License (ODbL). Road data is requested from the public Overpass server `overpass.private.coffee`, as described in [OpenStreetMap requests](#openstreetmap-requests).
- **Esri map tiles**: the Streets and Satellite map layers are © Esri and its data providers.

### Trademarks

GoPro, MAX, HERO, and Mission are trademarks of GoPro, Inc. Mapillary is a trademark of Meta Platforms, Inc. Google and Street View are trademarks of Google LLC.

## Security

See [SECURITY.md](SECURITY.md) for supported versions and how to report a vulnerability.

## License

See [LICENSE](LICENSE).

## Disclaimer

GoPro Workflow is an independent project and is not endorsed by, sponsored by, or affiliated with GoPro, Meta, Mapillary, or Google. Product and service names belong to their respective owners.
