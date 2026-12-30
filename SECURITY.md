# Security Policy

## Supported versions

Only the latest release receives security fixes.

| Version | Supported |
|---|---|
| 6.8.x (latest) | ✅ |
| 6.7 and older (including betas) | ❌ |

## Reporting a vulnerability

**Do not report security issues through public GitHub issues.**

Report security issues privately through **GitHub Private Vulnerability Reporting**. Open the **Security** tab of this repository and select **Report a vulnerability**.

Please include:

- The GoPro Workflow version and build
- The affected component, such as the Street View API/OAuth, the Mapillary upload, file handling, or the bundled tools
- Steps to reproduce the issue
- The potential impact

**Do not** include real OAuth tokens, client secrets, or personal credentials in your report. Remove them or replace them with placeholders.

You can expect an acknowledgement within 14 days. This is a hobby project, so fixes are made on a best-effort basis.

## Credentials and tokens

GoPro Workflow stores Google OAuth tokens locally in `credentials/svs_oauth_token.json`. This file must not be shared or committed to version control.

If you believe a token or credential has been exposed:

1. Revoke the app's access in your Google Account under **Security** > **Third-party apps with account access**.
2. Delete `credentials/svs_oauth_token.json`.
3. Sign in again from **Configuration** > **Street View API**.

## Bundled third-party tools

Report vulnerabilities in FFmpeg, ExifTool, or mapillary_tools to the project that maintains the tool. Updated versions of these tools are included in a later GoPro Workflow release.
